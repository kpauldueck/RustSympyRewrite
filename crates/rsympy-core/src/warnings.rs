//! Python's `warnings`: what SymPy warns of ([`warn`]), and who listens
//! ([`catch`]). Without a listener a warning leaves no trace: Python would
//! write it to stderr.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::pyobj::Obj;

/// A warning that was given.
#[derive(Clone, Debug)]
pub struct Warning {
    /// Its class.
    pub category: ErrorKind,
    /// `str(warning)`, where rsympy knows it.
    pub message: Option<String>,
    /// Whether it names the code that SymPy's user wrote as its source
    /// (`stacklevel`).
    pub of_user: bool,
    /// The object, where its class is one that Python code made; `category`
    /// is then the class of Python's that it is made from.
    pub(crate) object: Option<Obj>,
}

/// What to do with a warning.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Action {
    /// Raise it.
    Error,
    Ignore,
    /// Show it, or give it to the listener.
    Show,
}

/// Whether a filter is for a warning.
type Matches = Rc<dyn Fn(&Warning) -> bool>;

/// Takes the warnings that are shown.
pub type Listener = Rc<dyn Fn(&Warning)>;

/// `warnings.filters` and `warnings.showwarning` between the start and the
/// end of a [`catch`].
#[derive(Clone, Default)]
struct State {
    /// The newest is the last.
    filters: Vec<(Action, Matches)>,
    listener: Option<Listener>,
}

thread_local! {
    static STATES: RefCell<Vec<State>> = RefCell::default();
    static MUTED: Cell<bool> = const { Cell::new(false) };
}

/// Ends all of them.
pub(crate) fn reset() {
    let states = STATES.take();
    drop(states);
}

/// Whether a warning can have an effect.
pub fn is_heard() -> bool {
    !MUTED.get() && STATES.with_borrow(|s| !s.is_empty())
}

/// `warnings.warn(message, category)`.
pub fn warn(category: ErrorKind, message: impl Into<String>) {
    give(Warning {
        category,
        message: Some(message.into()),
        of_user: true,
        object: None,
    });
}

/// `warnings.warn(warning)`.
pub fn give(warning: Warning) {
    if MUTED.get() {
        return;
    }
    let Some(state) = STATES.with_borrow(|s| s.last().cloned()) else {
        return;
    };
    let action = (state.filters.iter().rev())
        .find(|f| (f.1)(&warning))
        .map_or(Action::Show, |f| f.0);
    match action {
        Action::Error if let Some(o) = &warning.object => crate::parsing::pyrun::raise_made(o),
        Action::Error => raise(warning.category, warning.message.unwrap_or_default()),
        Action::Ignore => {}
        Action::Show => {
            if let Some(listener) = state.listener {
                listener(&warning);
            }
        }
    }
}

/// `with warnings.catch_warnings(...): f()`, `listener` taking what is shown
/// if there is one.
pub fn catch<T>(listener: Option<Listener>, f: impl FnOnce() -> T) -> T {
    struct Open(usize);
    impl Drop for Open {
        fn drop(&mut self) {
            let ended = STATES.with_borrow_mut(|s| s.split_off(self.0.min(s.len())));
            drop(ended);
        }
    }
    let open = STATES.with_borrow_mut(|s| {
        let mut state = s.last().cloned().unwrap_or_default();
        if listener.is_some() {
            state.listener = listener;
        }
        s.push(state);
        Open(s.len() - 1)
    });
    let answer = f();
    drop(open);
    answer
}

/// `warnings.filterwarnings(action, category=category)` with a test of the
/// message; `category` `None` is `Warning`.
pub fn filter(
    action: Action,
    category: Option<ErrorKind>,
    message: impl Fn(&Warning) -> bool + 'static,
) {
    let matches =
        move |w: &Warning| category.is_none_or(|c| w.category.is_subclass_of(c)) && message(w);
    STATES.with_borrow_mut(|s| {
        // (outside of `catch` it lasts until `reset`)
        if s.is_empty() {
            s.push(State::default());
        }
        let state = s.last_mut().expect("just seen");
        state.filters.push((action, Rc::new(matches)));
    });
}

/// `warnings.resetwarnings()`.
pub fn reset_filters() {
    STATES.with_borrow_mut(|s| {
        if let Some(state) = s.last_mut() {
            state.filters.clear();
        }
    });
}

/// Runs `f`, which stands for no Python call, without its warnings.
pub fn muted<T>(f: impl FnOnce() -> T) -> T {
    let before = MUTED.replace(true);
    let answer = f();
    MUTED.set(before);
    answer
}
