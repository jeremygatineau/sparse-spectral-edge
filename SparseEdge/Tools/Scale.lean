module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Positivity
public meta import Lean.Elab.Tactic
public meta import Mathlib.Data.Nat.Prime.Defs

@[expose] public section


/-! # `scale`: error budgets by linear arithmetic over exponents

An error budget compares monomials: from `0 < c`, `c ≤ q` and `u ≤ 1/q^150` it follows that
`c*u ≤ 1/q^149`. The logarithms turn this into a linear problem in `log q`, `log c`, `log u`.

* `scale` proves `a ≤ b`, `a < b` or `a = b` between positive real monomials from the facts of the same
  kind in the context. `scale [h₁, h₂]` uses only the listed facts and is faster in a large context.

      example (hq : 1 ≤ q) (hc : 0 < c) (cq : c ≤ q) (h : 1/q^9 ≤ c*u) : 1/u ≤ q^10 := by scale

  A monomial is built from products, quotients, natural and real powers, roots, `Real.exp` and numerals.
  Every other subterm, such as `1+x`, is an atom and has to be positive. Positivity passes along the facts:
  here `1 ≤ q` gives `0 < q`, and then `h` gives `0 < u`. For quantities that may vanish, insert the bound
  first with `grw`. For conjunctions use `and_intros <;> scale`.
* `ladder h` with `h : c ≤ y` proves inequalities between polynomials in `y`. For consecutive exponents
  `a < b` that occur it adds `c^j*y^a ≤ y^b` with `j = min (b-a) 3`, and calls `linarith`.
* `scale [h₁, …] with h` does both. This is needed if polynomials occur as arguments of exponentials.

      example (h : 10 ≤ y) : Real.exp (-y^120)*(4*Real.exp (y^24)) < 1 := by scale with h

**Method.** `IsLog x l` says that `x` is positive with logarithm `l`. It is computed by recursion on `x`.
Numerals are factored, and each odd prime is placed between two powers of 2 with a precision of one
percent, so numerical constants need no separate treatment. The rest is one call of `linarith`. -/

open Lean Meta Elab Tactic Qq Mathlib.Tactic Mathlib.Meta
namespace SparseEdge.Scale

/-! ### Logarithms of monomials -/

/-- The number `x` is positive and has logarithm `l`. -/
structure IsLog (x l : ℝ) : Prop where
  pos : 0 < x
  log : Real.log x = l

section
variable {x y l m : ℝ}

lemma IsLog.atom (h : 0 < x) : IsLog x (Real.log x) := ⟨h, rfl⟩
lemma IsLog.one : IsLog (1:ℕ) 0 := ⟨by simp, by simp⟩
lemma IsLog.exp (t : ℝ) : IsLog (Real.exp t) t := ⟨t.exp_pos, t.log_exp⟩

lemma IsLog.mul (h : IsLog x l) (k : IsLog y m) : IsLog (x*y) (l+m) :=
  ⟨mul_pos h.pos k.pos, by rw [Real.log_mul h.pos.ne' k.pos.ne', h.log, k.log]⟩

lemma IsLog.div (h : IsLog x l) (k : IsLog y m) : IsLog (x/y) (l-m) :=
  ⟨div_pos h.pos k.pos, by rw [Real.log_div h.pos.ne' k.pos.ne', h.log, k.log]⟩

lemma IsLog.inv (h : IsLog x l) : IsLog x⁻¹ (-l) := ⟨inv_pos.2 h.pos, by rw [Real.log_inv, h.log]⟩

lemma IsLog.pow (h : IsLog x l) {n : ℕ} {t : ℝ} (e : n = t) : IsLog (x^n) (t*l) :=
  ⟨pow_pos h.pos n, by rw [Real.log_pow, h.log, e]⟩

lemma IsLog.rpow (h : IsLog x l) (t : ℝ) : IsLog (x^t) (t*l) :=
  ⟨Real.rpow_pos_of_pos h.pos t, by rw [Real.log_rpow h.pos, h.log]⟩

lemma IsLog.sqrt (h : IsLog x l) : IsLog √x (l/2) :=
  ⟨Real.sqrt_pos.2 h.pos, by rw [Real.log_sqrt h.pos.le, h.log]⟩

/-- The prime factors of numerals are atoms. -/
lemma IsLog.prime {p : ℕ} (h : 0 < p) (e : p = x) : IsLog p (Real.log x) := by
  rw [e]; exact .atom (e ▸ Nat.cast_pos.2 h)

/-- Pass from the cast of a natural number to the numeral. -/
lemma IsLog.cast {n : ℕ} (h : IsLog n l) (e : n = x) : IsLog x l := e ▸ h

/-- One step in the factorization of a numeral. -/
lemma IsLog.factor {p a n : ℕ} (h : IsLog p l) (k : IsLog a m) (e : p*a = n) : IsLog n (l+m) := by
  rw [← e, Nat.cast_mul]; exact h.mul k

/-- A prime between two powers of 2. -/
lemma prime_bounds {p b : ℕ} (hp : 0 < p) (h : 2^b ≤ p^100 ∧ p^100 ≤ 2^(b+1)) (e : p = x) (f : b = y) :
    y*Real.log 2 ≤ 100*Real.log x ∧ 100*Real.log x ≤ (y+1)*Real.log 2 := by
  have h1 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h.1)
  have h2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h.2)
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_add, e, f] at h1 h2
  exact_mod_cast And.intro h1 h2

lemma two_bounds : 69/100 < Real.log 2 ∧ Real.log 2 < 7/10 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-! ### Inequalities and their logarithms -/

lemma log_le (h : IsLog x l) (k : IsLog y m) (e : x ≤ y) : l ≤ m := h.log ▸ k.log ▸ Real.log_le_log h.pos e
lemma log_lt (h : IsLog x l) (k : IsLog y m) (e : x < y) : l < m := h.log ▸ k.log ▸ Real.log_lt_log h.pos e

lemma of_log_le (h : IsLog x l) (k : IsLog y m) (e : ¬ m < l) : x ≤ y :=
  le_of_not_gt fun c => e (log_lt k h c)

lemma of_log_lt (h : IsLog x l) (k : IsLog y m) (e : ¬ m ≤ l) : x < y :=
  lt_of_not_ge fun c => e (log_le k h c)

/-- Lower powers of `y ≥ c` are smaller by powers of `c`. -/
lemma power_step {c : ℝ} (hc : 1 ≤ c) (h : c ≤ y) {a b j : ℕ} (e : a+j ≤ b) : c^j*y^a ≤ y^b := by
  have hy := hc.trans h
  calc c^j*y^a ≤ y^j*y^a := by gcongr
    _ = y^(a+j) := by ring
    _ ≤ y^b := pow_le_pow_right₀ hy e

end

meta section

/-! ### Computation of logarithms -/

/-- What `scale` knows: the logarithms of the atoms seen so far, the odd primes in the numerals,
and whether an exponential occurs. -/
structure State where
  atoms : Std.HashMap Expr (Expr × Expr) := {}
  primes : List ℕ := []
  exp : Bool := false

/-- Computations which use and extend this knowledge. -/
abbrev M := StateRefT State MetaM

/-- The logarithm of `x` with its proof. -/
abbrev Log (x : Q(ℝ)) := (l : Q(ℝ)) × Q(IsLog $x $l)

/-- A natural number as a real numeral, or as a cast if it is not a literal. -/
def castNat (n : Q(ℕ)) : MetaM ((t : Q(ℝ)) × Q(($n : ℝ) = $t)) := do
  try
    let r ← (← NormNum.derive q(($n : ℝ))).toSimpResult
    return ⟨r.expr, ← r.getProof⟩
  catch _ => return ⟨q($n), q(rfl)⟩

/-- Combine the logarithms of `p` and `a` into the one of `n = p*a`. -/
def Log.factor {p a : ℕ} (n : ℕ) : Log q(($p : ℕ)) → Log q(($a : ℕ)) → MetaM (Log q(($n : ℕ)))
  | ⟨_, h⟩, ⟨_, k⟩ => do
    let e : Q($p * $a = $n) ← mkDecideProof q($p * $a = $n)
    return ⟨_, q(IsLog.factor $h $k $e)⟩

/-- The logarithm of a natural number `n ≥ 1` as a sum over its prime factors. -/
partial def logNumeral (n : ℕ) : M (Log q(($n : ℕ))) := do
  if n = 1 then
    have h : Q(IsLog (1 : ℕ) 0) := q(IsLog.one)
    return ⟨q(0), h⟩
  let p := n.minFac
  if p < n then return ← Log.factor n (← logNumeral p) (← logNumeral (n/p))
  if p ≠ 2 then modify fun s => { s with primes := s.primes.insert p }
  let h : Q(0 < $n) ← mkDecideProof q(0 < $n)
  let ⟨_, e⟩ ← castNat (toExpr n)
  return ⟨_, q(IsLog.prime $h $e)⟩

/-- An atom is positive by `positivity`. -/
def logAtom (x : Q(ℝ)) : M (Log x) := do
  if let some (l, h) := (← get).atoms.get? x then return ⟨l, h⟩
  let .positive h ← Positivity.catchNone (Positivity.core q(inferInstance) (some q(inferInstance)) x)
    | throwError "`scale` cannot see that `{x}` is positive"
  modify fun s => { s with atoms := s.atoms.insert x (q(Real.log $x), q(IsLog.atom $h)) }
  return ⟨_, q(IsLog.atom $h)⟩

/-- The logarithm of a monomial. -/
partial def log (x : Q(ℝ)) : M (Log x) := withReducible do
  if let some n := x.nat? then
    if n = 0 then throwError "`scale` cannot use the number 0"
    let ⟨l, h⟩ ← logNumeral n
    let ⟨_, e⟩ ← castNat (toExpr n)
    have e : Q((($n : ℕ) : ℝ) = $x) := e
    return ⟨l, q(IsLog.cast $h $e)⟩
  let compound : M (Log x) := do match x with
    | ~q($a * $b) => let ⟨_, h⟩ ← log a; let ⟨_, k⟩ ← log b; return ⟨_, q(IsLog.mul $h $k)⟩
    | ~q($a / $b) => let ⟨_, h⟩ ← log a; let ⟨_, k⟩ ← log b; return ⟨_, q(IsLog.div $h $k)⟩
    | ~q($a⁻¹) => let ⟨_, h⟩ ← log a; return ⟨_, q(IsLog.inv $h)⟩
    | ~q($a ^ ($n : ℕ)) => let ⟨_, h⟩ ← log a; let ⟨_, e⟩ ← castNat n; return ⟨_, q(IsLog.pow $h $e)⟩
    | ~q($a ^ ($t : ℝ)) => let ⟨_, h⟩ ← log a; return ⟨_, q(IsLog.rpow $h $t)⟩
    | ~q(√$a) => let ⟨_, h⟩ ← log a; return ⟨_, q(IsLog.sqrt $h)⟩
    | ~q(Real.exp $t) => modify ({ · with exp := true }); return ⟨_, q(IsLog.exp $t)⟩
    | _ => failure
  compound <|> logAtom x

/-- The logarithm of `x`, if `x` is visibly positive in the context of `g`. -/
def log? (g : MVarId) (x : Q(ℝ)) : M (Option (Log x)) := g.withContext do
  try return some (← log x) catch _ => return none

/-- From `0 < x` for a product or quotient `x`, pass to the only factor that is not visibly positive. -/
partial def reduce (g : MVarId) (x : Q(ℝ)) (h : Q(0 < $x)) : M ((y : Q(ℝ)) × Q(0 < $y)) := do
  match x with
  | ~q($a * $b) =>
    if let some ⟨_, k⟩ ← log? g a then return ← reduce g b q((mul_pos_iff_of_pos_left (IsLog.pos $k)).1 $h)
    if let some ⟨_, k⟩ ← log? g b then return ← reduce g a q((mul_pos_iff_of_pos_right (IsLog.pos $k)).1 $h)
    return ⟨x, h⟩
  | ~q($a / $b) =>
    if let some ⟨_, k⟩ ← log? g a then return ← reduce g b q((div_pos_iff_of_pos_left (IsLog.pos $k)).1 $h)
    if let some ⟨_, k⟩ ← log? g b then return ← reduce g a q((div_pos_iff_of_pos_right (IsLog.pos $k)).1 $h)
    return ⟨x, h⟩
  | _ => return ⟨x, h⟩

/-! ### The facts -/

/-- A fact `a ≤ b` or `a < b` between real numbers. -/
structure Fact where
  (a b : Q(ℝ))
  le : Q($a ≤ $b)
  lt : Option Q($a < $b) := none

/-- The facts proved by `hs`. An equation gives two, other statements none. -/
def readFacts (hs : List Expr) : MetaM (List Fact) := hs.flatMapM fun h => do
  let t : Q(Prop) ← whnfR (← instantiateMVars (← inferType h))
  match t with
  | ~q(($a : ℝ) ≤ $b) => return [{ a, b, le := h }]
  | ~q(($a : ℝ) < $b) => have h : Q($a < $b) := h; return [{ a, b, le := q(le_of_lt $h), lt := some h }]
  | ~q(($a : ℝ) = $b) =>
    have h : Q($a = $b) := h
    return [{ a, b, le := q(le_of_eq $h) }, { a := b, b := a, le := q(ge_of_eq $h) }]
  | _ => return []

/-- Take the logarithm of every fact `a ≤ b` with `0 < a`. If `0 < b` is not known, it is added to
the context of `g`, and the facts that are still waiting are tried again. Facts `0 < b` go to the context. -/
partial def takeLogs (g : MVarId) (waiting : List Fact) (done : List Expr := []) :
    M (MVarId × List Fact × List Expr) := do
  let mut (g, rest, logs) := (g, [], done)
  for f in waiting do
    if f.a.nat? = some 0 then
      if let some h := f.lt then unless h.isFVar do g := (← g.note (← mkFreshUserName `pos) h).2
      continue
    let some ⟨_, h⟩ ← log? g f.a | rest := f :: rest; continue
    let ⟨_, k⟩ ← if let some k ← log? g f.b then pure k else
      let ⟨_, pos⟩ ← reduce g f.b q(lt_of_lt_of_le (IsLog.pos $h) $f.le)
      g := (← g.note (← mkFreshUserName `pos) pos).2
      g.withContext (log f.b)
    logs := (match f.lt with | some e => q(log_lt $h $k $e) | none => q(log_le $h $k $f.le)) :: logs
  if rest.isEmpty || rest.length = waiting.length then return (g, rest, logs) else takeLogs g rest.reverse logs

/-- The logarithm of the prime `p` between two multiples of `log 2`, where `2^b ≤ p^100 ≤ 2^(b+1)`. -/
def primeFacts (p b : ℕ) : MetaM (List Expr) := do
  let h : Q(0 < $p) ← mkDecideProof q(0 < $p)
  let e : Q(2^$b ≤ $p^100 ∧ $p^100 ≤ 2^($b+1)) ← mkDecideProof q(2^$b ≤ $p^100 ∧ $p^100 ≤ 2^($b+1))
  let ⟨_, s⟩ ← castNat (toExpr p)
  let ⟨_, t⟩ ← castNat (toExpr b)
  return [q((prime_bounds $h $e $s $t).1), q((prime_bounds $h $e $s $t).2)]

/-- Move the negation of the goal, in terms of logarithms, to the context. What remains is `False`.
A goal `0 < b` is closed at once. -/
def goalLog (g : MVarId) : M (Option (FVarId × MVarId)) := g.withContext do
  let t : Q(Prop) ← whnfR (← instantiateMVars (← g.getType))
  match t with
  | ~q((0 : ℝ) < $b) => let ⟨_, h⟩ ← log b; g.assign q(IsLog.pos $h); return none
  | ~q(($a : ℝ) < $b) =>
    let (⟨l, h⟩, ⟨m, k⟩) := (← log a, ← log b)
    let e ← mkFreshExprMVarQ q(¬ $m ≤ $l)
    g.assign q(of_log_lt $h $k $e); e.mvarId!.intro1P
  | ~q(($a : ℝ) ≤ $b) =>
    let (⟨l, h⟩, ⟨m, k⟩) := (← log a, ← log b)
    let e ← mkFreshExprMVarQ q(¬ $m < $l)
    g.assign q(of_log_le $h $k $e); e.mvarId!.intro1P
  | _ => throwError "`scale` proves relations between positive real numbers, not{indentExpr t}"

/-! ### Powers of one large number -/

/-- The exponents of `y` in the monomials of the polynomial `e`, or of both sides of a relation `e`. -/
partial def exponents (y e : Expr) : List ℕ :=
  if e == y then [1] else match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b])
  | (``LE.le, #[_, _, a, b]) | (``LT.lt, #[_, _, a, b]) | (``Eq, #[_, a, b]) => exponents y a ∪ exponents y b
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    ((exponents y a).flatMap fun i => (exponents y b).map (i+·)).eraseDups
  | (``HPow.hPow, #[_, _, _, _, a, k]) => match k.nat? with
    | some k => (exponents y a).map (k*·)
    | none => [0]
  | (``Neg.neg, #[_, _, a]) | (``HDiv.hDiv, #[_, _, _, _, a, _]) => exponents y a
  | _ => [0]

/-- The statements proved by `hs`. -/
def statements (hs : List Expr) : MetaM (List Expr) := hs.mapM fun h => do instantiateMVars (← inferType h)

/-- For `h : c ≤ y`: compare consecutive powers of `y` that occur in `es`, and `log y` with `y`. -/
def ladderFacts (h : Term) (es : List Expr) : TacticM (List Expr) := do
  let (``LE.le, #[_, _, _, y]) := (← instantiateMVars (← inferType (← elabTerm h none))).getAppFnArgs
    | throwError "expected a fact `c ≤ y` with a numeral `c ≥ 1`, but got{indentD h}"
  let powers := (es.flatMap (exponents y)).eraseDups.filter (· ≠ 0) |>.mergeSort
  let steps ← ((0 :: powers).zip powers).mapM fun (a, b) => do
    `(power_step (by norm_num) $h (show $(quote a) + $(quote (min (b-a) 3)) ≤ $(quote b) by decide))
  let log ← `(Real.log_le_self ((zero_le_one.trans (by norm_num : (1:ℝ) ≤ _)).trans $h))
  (log :: steps).mapM fun t => Term.withSynthesize (elabTerm t none)

/-- `ladder h` with `h : c ≤ y` proves a polynomial inequality in `y` by comparing consecutive powers. -/
elab "ladder " h:term : tactic => withMainContext do
  let facts ← ladderFacts h ((← getMainTarget) :: (← statements (← getLocalHyps).toList))
  let t : Q(Prop) ← whnfR (← getMainTarget)
  if let ~q(($a : ℝ) < $b) := t then -- on a strict goal `linarith` would unfold the powers
    let e ← mkFreshExprMVarQ q(¬ $b ≤ $a)
    (← getMainGoal).assign q(lt_of_not_ge $e)
    replaceMainGoal [(← e.mvarId!.intro1P).2]
  liftMetaFinishingTactic (Linarith.linarith false facts)

/-! ### The tactic -/

/-- Prove the goal from the logarithms of the facts `hyps`. The function `more` supplies further facts
once the logarithms are known. If an exponential occurs, the facts themselves are used too, with the rest
of the context, since they may compare its arguments. Otherwise a fact in a user's list has to be usable. -/
def scale (hyps : List Expr) (listed : Bool) (more : List Expr → TacticM (List Expr)) : TacticM Unit := do
  let act (g : MVarId) : M (Option (MVarId × List Expr)) := do
    let (g, rest, logs) ← takeLogs g (← g.withContext (readFacts hyps))
    let some (v, g) ← goalLog g | return none
    let mut facts := .fvar v :: logs
    if (← get).exp then
      facts := facts ++ (if listed then hyps else []) ++ (← g.withContext getLocalHyps).toList
    else if let (true, f :: _) := (listed, rest) then
      throwError "`scale` cannot use{indentExpr (← inferType f.le)}\nsince the left side is not visibly positive"
    let primes ← (← get).primes.flatMapM fun p => primeFacts p (p^100).log2
    return (g, facts ++ q(two_bounds.1) :: q(two_bounds.2) :: primes)
  let some (g, facts) ← (act (← getMainGoal)).run' {} | replaceMainGoal []
  replaceMainGoal [g]
  withMainContext do
    let facts := facts ++ (← more (← statements facts))
    try liftMetaFinishingTactic (Linarith.linarith true facts) catch _ =>
      throwError "`scale` failed: no contradiction between{
        MessageData.joinSep ((← statements facts).map indentExpr) ""}"

/-- `scale` proves `a ≤ b`, `a < b` or `a = b` for positive monomials from the logarithms of the facts in
the context, `scale [h₁, …]` from the listed facts. `scale … with h` for `h : c ≤ y` compares also powers
of `y`, as they occur in `Real.exp (-y^2)`. See the header of this file. -/
syntax "scale" (" [" term,* "]")? (" with " term)? : tactic
elab_rules : tactic
  | `(tactic| scale $[[$ts,*]]? $[with $h]?) => withMainContext do
    let hyps ← match ts with
      | some ts => (ts.getElems.toList ++ h.toList).mapM fun t => elabTerm t none
      | none => pure (← getLocalHyps).toList
    let prove := scale hyps ts.isSome fun es => match h with
      | some h => ladderFacts h es
      | none => return []
    if (← whnfR (← getMainTarget)).isEq then
      evalTactic (← `(tactic| refine le_antisymm ?_ ?_))
      prove
    prove

end

end SparseEdge.Scale
