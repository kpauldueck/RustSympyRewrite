//! `scipy.integrate.quad`: QUADPACK's `dqagse` and `dqagie`
//! (`scipy/integrate/__quadpack.c`), an adaptive Gauss-Kronrod rule with the
//! epsilon algorithm.
//!
//! QUADPACK is by R. Piessens, E. de Doncker-Kapenga, C. Ueberhuber and
//! D. Kahaner and in the public domain.

#![allow(clippy::excessive_precision)]

const K21_WG: [f64; 5] = [
    0.06667134430868814,
    0.1494513491505806,
    0.21908636251598204,
    0.26926671930999635,
    0.29552422471475287,
];
const K21_XGK: [f64; 11] = [
    0.9956571630258081,
    0.9739065285171717,
    0.9301574913557082,
    0.8650633666889845,
    0.7808177265864169,
    0.6794095682990244,
    0.5627571346686047,
    0.4333953941292472,
    0.2943928627014602,
    0.14887433898163122,
    0.0,
];
const K21_WGK: [f64; 11] = [
    0.011694638867371874,
    0.032558162307964725,
    0.054755896574351995,
    0.07503967481091996,
    0.0931254545836976,
    0.10938715880229764,
    0.12349197626206584,
    0.13470921731147334,
    0.14277593857706009,
    0.14773910490133849,
    0.1494455540029169,
];
const K15_WG: [f64; 8] = [
    0.0,
    0.1294849661688697,
    0.0,
    0.27970539148927664,
    0.0,
    0.3818300505051189,
    0.0,
    0.4179591836734694,
];
const K15_XGK: [f64; 8] = [
    0.9914553711208126,
    0.9491079123427585,
    0.8648644233597691,
    0.7415311855993945,
    0.5860872354676911,
    0.4058451513773972,
    0.20778495500789848,
    0.0,
];
const K15_WGK: [f64; 8] = [
    0.022935322010529224,
    0.06309209262997856,
    0.10479001032225019,
    0.14065325971552592,
    0.1690047266392679,
    0.19035057806478542,
    0.20443294007529889,
    0.20948214108472782,
];

const EPMACH: f64 = f64::EPSILON;
const UFLOW: f64 = f64::MIN_POSITIVE;
const OFLOW: f64 = f64::MAX;

/// Where the integral goes from and to.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Interval {
    Finite(f64, f64),
    /// From this number to infinity.
    From(f64),
    /// From minus infinity to this number.
    To(f64),
    Line,
}

impl Interval {
    pub fn new(a: f64, b: f64) -> Interval {
        match (a == f64::NEG_INFINITY, b == f64::INFINITY) {
            (false, false) => Interval::Finite(a, b),
            (false, true) => Interval::From(a),
            (true, false) => Interval::To(b),
            (true, true) => Interval::Line,
        }
    }
}

/// What QUADPACK returns; `ier` tells what went wrong (0: nothing).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Integral {
    pub value: f64,
    pub error: f64,
    pub evaluations: usize,
    pub ier: u8,
}

/// The sums of one rule on one piece.
struct Rule {
    result: f64,
    abserr: f64,
    resabs: f64,
    resasc: f64,
}

fn rule(resk: f64, resg: f64, resabs: f64, resasc: f64, hlgth: f64) -> Rule {
    let dhlgth = hlgth.abs();
    let (resabs, resasc) = (resabs * dhlgth, resasc * dhlgth);
    let mut abserr = ((resk - resg) * hlgth).abs();
    if resasc != 0.0 && abserr != 0.0 {
        abserr = resasc * (200.0 * abserr / resasc).powf(1.5).min(1.0);
    }
    if resabs > UFLOW / (50.0 * EPMACH) {
        abserr = (EPMACH * 50.0 * resabs).max(abserr);
    }
    Rule {
        result: resk * hlgth,
        abserr,
        resabs,
        resasc,
    }
}

fn dqk21(f: &mut dyn FnMut(f64) -> f64, a: f64, b: f64) -> Rule {
    let centr = 0.5 * (a + b);
    let hlgth = 0.5 * (b - a);
    let fc = f(centr);
    let mut resg = 0.0;
    let mut resk = K21_WGK[10] * fc;
    let mut resabs = resk.abs();
    let (mut fv1, mut fv2) = ([0.0; 10], [0.0; 10]);
    for j in (1..10).step_by(2).chain((0..10).step_by(2)) {
        let absc = hlgth * K21_XGK[j];
        fv1[j] = f(centr - absc);
        fv2[j] = f(centr + absc);
        let fsum = fv1[j] + fv2[j];
        if j % 2 == 1 {
            resg += K21_WG[j / 2] * fsum;
        }
        resk += K21_WGK[j] * fsum;
        resabs += K21_WGK[j] * (f64::abs(fv1[j]) + f64::abs(fv2[j]));
    }
    let reskh = resk * 0.5;
    let mut resasc = K21_WGK[10] * (fc - reskh).abs();
    for (w, (v1, v2)) in K21_WGK.iter().zip(fv1.iter().zip(&fv2)) {
        resasc += w * ((v1 - reskh).abs() + (v2 - reskh).abs());
    }
    rule(resk, resg, resabs, resasc, hlgth)
}

/// The rule for `x = bound + dinf*(1 - t)/t`, with `t` from `a` to `b`.
fn dqk15i(f: &mut dyn FnMut(f64) -> f64, whole: Interval, a: f64, b: f64) -> Rule {
    let (bound, dinf, both) = match whole {
        Interval::From(x) => (x, 1.0, false),
        Interval::To(x) => (x, -1.0, false),
        _ => (0.0, 1.0, true),
    };
    let centr = 0.5 * (a + b);
    let hlgth = 0.5 * (b - a);
    let x = |t: f64| bound + dinf * (1.0 - t) / t;
    let mut fval = f(x(centr));
    if both {
        fval += f(-x(centr));
    }
    let fc = (fval / centr) / centr;
    let mut resg = fc * K15_WG[7];
    let mut resk = fc * K15_WGK[7];
    let mut resabs = resk.abs();
    let (mut fv1, mut fv2) = ([0.0; 7], [0.0; 7]);
    for j in 0..7 {
        let absc = hlgth * K15_XGK[j];
        let (t1, t2) = (centr - absc, centr + absc);
        let (mut v1, mut v2) = (f(x(t1)), f(x(t2)));
        if both {
            v1 += f(-x(t1));
            v2 += f(-x(t2));
        }
        fv1[j] = (v1 / t1) / t1;
        fv2[j] = (v2 / t2) / t2;
        let fsum = fv1[j] + fv2[j];
        resg += K15_WG[j] * fsum;
        resk += K15_WGK[j] * fsum;
        resabs += K15_WGK[j] * (f64::abs(fv1[j]) + f64::abs(fv2[j]));
    }
    let reskh = resk * 0.5;
    let mut resasc = K15_WGK[7] * (fc - reskh).abs();
    for (w, (v1, v2)) in K15_WGK.iter().zip(fv1.iter().zip(&fv2)) {
        resasc += w * ((v1 - reskh).abs() + (v2 - reskh).abs());
    }
    rule(resk, resg, resabs, resasc, hlgth)
}

/// `dqelg`: the epsilon algorithm. Returns the limit and its error.
struct Extrapolation {
    /// The index of the last element of `epstab`.
    n: usize,
    epstab: [f64; 52],
    res3la: [f64; 3],
    nres: usize,
}

impl Extrapolation {
    fn step(&mut self) -> (f64, f64) {
        const LIMEXP: usize = 49;
        let starting_n = self.n;
        let e = &mut self.epstab;
        self.nres += 1;
        let mut abserr = OFLOW;
        let mut result = e[self.n];
        let least = |abserr: f64, result: f64| abserr.max(5.0 * EPMACH * result.abs());
        if self.n < 2 {
            return (result, least(abserr, result));
        }
        e[self.n + 2] = e[self.n];
        let newelm = self.n / 2;
        e[self.n] = OFLOW;
        let mut k1 = self.n;
        for i in 0..newelm {
            let mut res = e[k1 + 2];
            let (e0, e1, e2) = (e[k1 - 2], e[k1 - 1], res);
            let e1abs = e1.abs();
            let delta2 = e2 - e1;
            let err2 = delta2.abs();
            let tol2 = e2.abs().max(e1abs) * EPMACH;
            let delta3 = e1 - e0;
            let err3 = delta3.abs();
            let tol3 = e1abs.max(e0.abs()) * EPMACH;
            if !(err2 > tol2 || err3 > tol3) {
                return (res, least(err2 + err3, res));
            }
            let e3 = e[k1];
            e[k1] = e1;
            let delta1 = e1 - e3;
            let err1 = delta1.abs();
            let tol1 = e1abs.max(e3.abs()) * EPMACH;
            if err1 <= tol1 || err2 <= tol2 || err3 <= tol3 {
                self.n = i + i;
                break;
            }
            let ss = 1.0 / delta1 + 1.0 / delta2 - 1.0 / delta3;
            if (ss * e1).abs() <= 1e-4 || ss.is_nan() || e1.is_nan() {
                self.n = i + i;
                break;
            }
            res = e1 + 1.0 / ss;
            e[k1] = res;
            k1 -= 2;
            let error = err2 + (res - e2).abs() + err3;
            if error <= abserr || error.is_nan() {
                abserr = error;
                result = res;
            }
        }
        if self.n == LIMEXP {
            self.n = 2 * (LIMEXP / 2);
        }
        let odd = starting_n % 2;
        for i in 0..=newelm {
            e[2 * i + odd] = e[2 * i + 2 + odd];
        }
        if self.n != starting_n {
            let from = starting_n - self.n;
            for i in 0..=self.n {
                e[i] = e[from + i];
            }
        }
        if self.nres < 4 {
            self.res3la[self.nres - 1] = result;
            abserr = OFLOW;
        } else {
            let [a, b, c] = self.res3la;
            abserr = (result - c).abs() + (result - b).abs() + (result - a).abs();
            self.res3la = [b, c, result];
        }
        (result, least(abserr, result))
    }
}

/// `dqpsrt`: keeps the pieces in the order of their errors.
fn dqpsrt(
    limit: usize,
    last: usize,
    maxerr: &mut usize,
    elist: &[f64],
    iord: &mut [usize],
    nrmax: &mut usize,
) {
    if last <= 2 {
        (iord[0], iord[1]) = (0, 1);
        *maxerr = iord[*nrmax];
        return;
    }
    let errmax = elist[*maxerr];
    while *nrmax > 0 && errmax > elist[iord[*nrmax - 1]] {
        iord[*nrmax] = iord[*nrmax - 1];
        *nrmax -= 1;
    }
    let jupbn = if last > limit / 2 + 2 {
        limit + 2 - last
    } else {
        last - 1
    };
    let errmin = elist[last - 1];
    let jbnd = jupbn - 1;
    let mut place = None;
    for i in *nrmax + 1..=jbnd {
        if errmax >= elist[iord[i]] {
            place = Some(i);
            break;
        }
        iord[i - 1] = iord[i];
    }
    if let Some(i) = place {
        iord[i - 1] = *maxerr;
        let mut k = jbnd;
        for _ in i..=jbnd {
            if errmin < elist[iord[k]] {
                break;
            }
            iord[k + 1] = iord[k];
            k -= 1;
        }
        if errmin < elist[iord[k]] {
            iord[k + 1] = last - 1;
        } else {
            iord[i] = last - 1;
        }
    } else {
        iord[jbnd] = *maxerr;
        iord[jupbn] = last - 1;
    }
    *maxerr = iord[*nrmax];
}

/// The integral of `f`, as `quad` works it out: `dqagse` for a finite
/// interval, `dqagie` for the others.
pub fn quad(
    f: &mut dyn FnMut(f64) -> f64,
    interval: Interval,
    epsabs: f64,
    epsrel: f64,
    limit: usize,
) -> Integral {
    let mut out = Integral {
        value: 0.0,
        error: 0.0,
        evaluations: 0,
        ier: 6,
    };
    if limit < 1 || epsabs <= 0.0 && epsrel < f64::max(50.0 * EPMACH, 0.5e-28) {
        return out;
    }
    let (a, b, finite) = match interval {
        Interval::Finite(a, b) => (a, b, true),
        _ => (0.0, 1.0, false),
    };
    let mut on = |a: f64, b: f64| {
        if finite {
            dqk21(f, a, b)
        } else {
            dqk15i(f, interval, a, b)
        }
    };
    let evaluations = |last: usize| match interval {
        Interval::Finite(..) => 42 * last - 21,
        Interval::Line => 2 * (30 * last - 15),
        _ => 30 * last - 15,
    };
    out.ier = 0;
    let first = on(a, b);
    (out.value, out.error) = (first.result, first.abserr);
    let defabs = first.resabs;
    let dres = out.value.abs();
    let mut errbnd = epsabs.max(epsrel * dres);
    if out.error <= 100.0 * EPMACH * defabs && out.error > errbnd {
        out.ier = 2;
    }
    if limit == 1 {
        out.ier = 1;
    }
    out.evaluations = evaluations(1);
    if out.ier != 0 || out.error <= errbnd && out.error != first.resasc || out.error == 0.0 {
        return out;
    }
    // (each of the five has as many places)
    rsympy_num::limit::before_items(limit, 40, String::new);
    let mut alist = vec![0.0; limit];
    let mut blist = vec![0.0; limit];
    let mut rlist = vec![0.0; limit];
    let mut elist = vec![0.0; limit];
    let mut iord = vec![0; limit + 1];
    (alist[0], blist[0], rlist[0], elist[0]) = (a, b, out.value, out.error);
    let mut table = Extrapolation {
        n: 1,
        epstab: [0.0; 52],
        res3la: [0.0; 3],
        nres: 0,
    };
    table.epstab[0] = out.value;
    let mut errmax = out.error;
    let (mut maxerr, mut nrmax) = (0, 0);
    let mut area = out.value;
    let mut errsum = out.error;
    out.error = OFLOW;
    let mut ktmin = 0;
    let (mut extrap, mut noext) = (false, false);
    let (mut iroff1, mut iroff2, mut iroff3) = (0, 0, 0);
    let mut ierror = 0;
    let (mut small, mut erlarg, mut ertest, mut correc) = (0.0, 0.0, 0.0, 0.0);
    let least = (1.0 - 50.0 * EPMACH) * defabs;
    let same_sign = if finite { dres >= least } else { dres > least };
    // (whether the sum of the pieces is the result: LINE115)
    let mut summed = false;
    let mut last = 1;
    'pieces: for l in 1..limit {
        rsympy_num::limit::tick();
        last = l + 1;
        let (a1, b2) = (alist[maxerr], blist[maxerr]);
        let b1 = 0.5 * (a1 + b2);
        let a2 = b1;
        let erlast = errmax;
        let (r1, r2) = (on(a1, b1), on(a2, b2));
        let area12 = r1.result + r2.result;
        let error12 = r1.abserr + r2.abserr;
        errsum = errsum + error12 - errmax;
        area = area + area12 - rlist[maxerr];
        if r1.resasc != r1.abserr && r2.resasc != r2.abserr {
            let far = (rlist[maxerr] - area12).abs() > 1e-5 * area12.abs();
            if !(far || error12 < 0.99 * errmax) {
                if extrap {
                    iroff2 += 1;
                } else {
                    iroff1 += 1;
                }
            }
            if l > 9 && error12 > errmax {
                iroff3 += 1;
            }
        }
        errbnd = epsabs.max(epsrel * area.abs());
        if iroff1 + iroff2 >= 10 || iroff3 >= 20 {
            out.ier = 2;
        }
        if iroff2 >= 5 {
            ierror = 3;
        }
        if last == limit {
            out.ier = 1;
        }
        if a1.abs().max(b2.abs()) <= (1.0 + 100.0 * EPMACH) * (a2.abs() + 1000.0 * UFLOW) {
            out.ier = 4;
        }
        // (the worse half stays where it is)
        let halves = [(a1, b1, r1), (a2, b2, r2)];
        let [one, two] = &halves;
        let (here, new) = if two.2.abserr > one.2.abserr {
            (two, one)
        } else {
            (one, two)
        };
        for (i, (a, b, r)) in [(maxerr, here), (l, new)] {
            (alist[i], blist[i], rlist[i], elist[i]) = (*a, *b, r.result, r.abserr);
        }
        dqpsrt(limit, last, &mut maxerr, &elist, &mut iord, &mut nrmax);
        errmax = elist[maxerr];
        if errsum <= errbnd {
            summed = true;
            break;
        }
        if out.ier != 0 {
            break;
        }
        if l == 1 {
            small = if finite { (b - a).abs() * 0.375 } else { 0.375 };
            erlarg = errsum;
            ertest = errbnd;
            table.epstab[1] = area;
            continue;
        }
        if noext {
            continue;
        }
        erlarg -= erlast;
        if (b1 - a1).abs() > small {
            erlarg += error12;
        }
        if !extrap {
            if (blist[maxerr] - alist[maxerr]).abs() > small {
                continue;
            }
            extrap = true;
            nrmax = 1;
        }
        if ierror != 3 && erlarg > ertest {
            let jupbnd = if last > 2 + limit / 2 {
                limit + 3 - last
            } else {
                last
            };
            while nrmax < jupbnd {
                maxerr = iord[nrmax];
                errmax = elist[maxerr];
                if (blist[maxerr] - alist[maxerr]).abs() > small {
                    continue 'pieces;
                }
                nrmax += 1;
            }
        }
        table.n += 1;
        table.epstab[table.n] = area;
        let (reseps, abseps) = table.step();
        ktmin += 1;
        if ktmin > 5 && out.error < 1e-3 * errsum {
            out.ier = 5;
        }
        if abseps < out.error || abseps.is_nan() {
            ktmin = 0;
            (out.value, out.error) = (reseps, abseps);
            correc = erlarg;
            ertest = epsabs.max(epsrel * reseps.abs());
            if out.error <= ertest {
                break;
            }
        }
        if table.n == 0 {
            noext = true;
        }
        if out.ier == 5 {
            break;
        }
        maxerr = iord[0];
        errmax = elist[maxerr];
        nrmax = 0;
        extrap = false;
        small *= 0.5;
        erlarg = errsum;
    }
    let mut diverging = false;
    if out.error == OFLOW {
        summed = true;
    } else if !summed {
        if out.ier + ierror == 0 {
            diverging = true;
        } else {
            if ierror == 3 {
                out.error += correc;
            }
            if out.ier == 0 {
                out.ier = 3;
            }
            if out.value != 0.0 && area != 0.0 {
                if out.error / out.value.abs() > errsum / area.abs() {
                    summed = true;
                } else {
                    diverging = true;
                }
            } else if out.error > errsum {
                summed = true;
            } else {
                diverging = area != 0.0;
            }
        }
    }
    if diverging {
        // (LINE110: a test on divergence)
        let tiny = !same_sign && out.value.abs().max(area.abs()) <= defabs * 0.01;
        let ratio = out.value / area;
        // (not `contains`: with no number, neither holds)
        let (low, high) = (ratio < 0.01, ratio > 100.0);
        if !tiny && (low || high || errsum > area.abs()) {
            out.ier = 6;
        }
    }
    if summed {
        out.value = rlist[..last].iter().fold(0.0, |s, r| s + r);
        out.error = errsum;
    }
    if out.ier > 2 {
        out.ier -= 1;
    }
    out.evaluations = evaluations(last);
    out
}
