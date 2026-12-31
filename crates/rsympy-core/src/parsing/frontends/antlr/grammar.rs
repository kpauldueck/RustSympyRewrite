//! The shape of a grammar's tables (`generated_antlr.rs`).

/// What ANTLR generated for one language: a lexer and a parser.
pub(super) struct Grammar {
    /// `serializedATN()` of the lexer.
    pub lexer: &'static [i32],
    /// `serializedATN()` of the parser.
    pub parser: &'static [i32],
    pub literal: &'static [&'static str],
    pub symbolic: &'static [&'static str],
    pub rules: &'static [Rule],
}

/// One method of the generated parser class.
pub(super) struct Rule {
    pub name: &'static str,
    /// The class of the context it makes, without "Context".
    pub label: &'static str,
    /// The state it enters with.
    pub start: i32,
    /// Left-recursive: `enterRecursionRule` instead of `enterRule`.
    pub recursive: bool,
    /// The body of its `try`.
    pub body: &'static [Op],
}

/// A statement of a generated parser method.
pub(super) enum Op {
    /// `self.state = n`
    State(i32),
    /// `self._errHandler.sync(self)`
    Sync,
    /// `self.match(token)`
    Match(i32),
    /// `if not (_la == ...): recoverInline else: reportMatch; consume`
    MatchSet(&'static [i32]),
    /// `self.<rule>(precedence)`
    Call(usize, i32),
    /// `localctx.<name> = <Match or Call>`
    Field(&'static str, &'static Op),
    /// `self.enterOuterAlt(localctx, n)`
    OuterAlt,
    /// `localctx = <Label>Context(self, localctx)`
    Relabel(&'static str),
    /// `self._ctx = localctx`
    SetCtx,
    /// `self._ctx.stop = self._input.LT(-1)`
    Stop,
    /// `localctx = <Label>Context(...); self.pushNewRecursionContext(...)`
    Push(&'static str),
    /// `if not self.precpred(self._ctx, n): raise FailedPredicateException`
    PrecPred(i32),
    /// `token = LA(1)`, and `if token in [...]` for each; whether anything
    /// else is a `NoViableAltException`.
    Switch(&'static [(&'static [i32], &'static [Op])], bool),
    /// `if _la == ...:`
    If(&'static [i32], &'static [Op]),
    /// `while _la == ...:`
    While(&'static [i32], &'static [Op]),
    /// `while True: ...; if not (_la == ...): break`
    DoWhile(&'static [i32], &'static [Op]),
    /// `la_ = adaptivePredict(decision)`, and `if la_ == n:` for each.
    Predict(usize, &'static [(u32, &'static [Op])]),
    /// `while _alt != leave and _alt != INVALID: if _alt == 1: body; tail`,
    /// predicting before each turn; in an `at_least_once` loop only from the
    /// second on, and another alternative there is a `NoViableAltException`.
    Loop {
        decision: usize,
        leave: u32,
        at_least_once: bool,
        body: &'static [Op],
        tail: &'static [Op],
    },
}
