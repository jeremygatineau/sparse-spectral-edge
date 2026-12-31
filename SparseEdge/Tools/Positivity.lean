module

public import Mathlib.Tactic.Positivity
public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.Assumption
public meta import Mathlib.Tactic.Positivity

public meta section


/-! # `positivity_lemma`: teach `positivity` about a definition

The tactic `positivity` knows the sign of sums, products, powers and roots, and it reads hypotheses such as
`0 ≤ x` and `1 < d`. For a new function it needs an extension. The command

    lemma reg_nonneg (he : 0 < η) (Q : Matrix n n ℂ) : 0 ≤ reg η Q := …
    positivity_lemma reg_nonneg

registers a lemma with conclusion `0 ≤ f a b …` or `0 < f a b …` as such an extension. Its hypotheses are
taken from the context or proved by `positivity`. From then on

    example (he : 0 < η) (hd : 1 < d) : 0 ≤ d*reg η Q^3/(1+reg (2*η) Q) := by positivity

works, and so do all tactics that call `positivity`, such as `gcongr`, `scale` and `size`. Write the command
directly after the lemma. If `f` is nonnegative in general and positive under more hypotheses, register both
lemmas. -/

open Lean Meta Elab Command Qq Mathlib.Meta.Positivity
namespace SparseEdge

/-- Prove `goal` with the lemma `lem`. Its hypotheses are taken from the context or proved by `positivity`. -/
def applyLemma (lem : Name) (goal : Q(Prop)) : MetaM Q($goal) := do
  let proof ← mkFreshExprMVarQ goal
  for h in ← proof.mvarId!.apply (← mkConstWithFreshMVarLevels lem) do
    unless ← h.isAssigned <||> h.assumptionCore do Mathlib.Meta.Positivity.positivity h
  instantiateMVars proof

/-- The sign of `e` according to the lemma `lem`, whose conclusion is `0 ≤ f …` or `0 < f …`. -/
def positivityBy (lem : Name) {u : Level} {α : Q(Type u)} (zα : Q(Zero $α)) (pα? : Option Q(PartialOrder $α))
    (e : Q($α)) : MetaM (Strictness zα e pα?) := match pα? with
  | none => return .none
  | some _ => do
    if (← getConstInfo lem).type.getForallBody.isAppOf ``LT.lt then
      return .positive (← applyLemma lem q(0 < $e))
    else return .nonnegative (← applyLemma lem q(0 ≤ $e))

/-- `positivity_lemma h` makes `positivity` use the lemma `h : … → 0 ≤ f a b …` or `h : … → 0 < f a b …`. -/
elab "positivity_lemma " lem:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo lem
  let some e := (← getConstInfo name).type.getForallBody.getAppArgs[3]?
    | throwErrorAt lem "expected a lemma with conclusion `0 ≤ f …` or `0 < f …`"
  let some f := e.getAppFn.constName?
    | throwErrorAt lem "the right side of the conclusion is not an application of a constant"
  let holes ← e.getAppArgs.mapM fun _ => `(_)
  let pattern ← `(@$(mkCIdent f) $holes*)
  let ext := mkIdent (name.componentsRev.head! ++ `positivityExt)
  elabCommand (← `(command| @[positivity $pattern:term] meta def $ext:ident : PositivityExt where
    eval := positivityBy $(quote name)))

end SparseEdge
