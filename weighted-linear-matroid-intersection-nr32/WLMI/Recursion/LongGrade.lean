import WLMI.Recursion.LongRisk

/-! # Calculus of monomial upper bounds

The three degrees keep track of a logarithmic parameter, the number of
columns and the twentieth root of the rank. They upper bound costs that
have already been derived from the operational semantics.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

structure Units (B n u : ℕ) : Prop where
  min : 1000000000000 ≤ B
  pos : 0 < n
  rank : 0 < u

structure Grade (B n u x j a g : ℕ) : Prop where
  bound : x ≤ n^a * (B^j * u^g)

namespace Grade
variable {x y p q v w : ℕ} (H : Units B n u)

theorem prod (hx : Grade B n u x j a g) (hy : Grade B n u y p q v) :
    Grade B n u (x*y) (j+p) (a+q) (g+v) :=
  ⟨(Nat.mul_le_mul hx.bound hy.bound).trans_eq (by rw [pow_add,pow_add,pow_add]; ring)⟩

theorem raised (hx : Grade B n u x j a g) (p : ℕ) :
    Grade B n u (x^p) (j*p) (a*p) (g*p) :=
  ⟨(Nat.pow_le_pow_left hx.bound p).trans_eq (by rw [mul_pow,mul_pow,pow_mul,pow_mul,pow_mul])⟩

theorem transit (hy : Grade B n u y j a g) (hx : x ≤ y) :
    Grade B n u x j a g := ⟨hx.trans hy.bound⟩
include H

theorem upper (hx : Grade B n u x j a g) (hj : j ≤ p) (ha : a ≤ q) (hg : g ≤ v) :
    x ≤ n^q * (B^p * u^v) := hx.bound.trans
  (Nat.mul_le_mul (Nat.pow_le_pow_right H.pos ha)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by have := H.min; omega) hj)
    (Nat.pow_le_pow_right H.rank hg)))

theorem limit (hx : Grade B n u x j a g) (hj : j ≤ p) (ha : a ≤ q) (hg : g ≤ v) :
    Grade B n u x p q v := ⟨upper H hx hj ha hg⟩

theorem plus (hx : Grade B n u x j a g) (hy : Grade B n u y p q v) :
    Grade B n u (x+y) (max j p+1) (max a q) (max g v) := by
  have hs := Nat.add_le_add (upper H hx (le_max_left j p) (le_max_left a q) (le_max_left g v))
    (upper H hy (le_max_right j p) (le_max_right a q) (le_max_right g v))
  rw [← two_mul] at hs
  exact ⟨(hs.trans (Nat.mul_le_mul_right _ (show 2 ≤ B by have := H.min; omega))).trans_eq
    (by rw [pow_succ]; ring)⟩

theorem scalar (hx : x ≤ 1000000000000) : Grade B n u x 1 0 0 :=
  ⟨by simpa only [pow_zero,pow_one,one_mul,mul_one] using hx.trans H.min⟩

omit H in theorem log (hx : x ≤ B) : Grade B n u x 1 0 0 :=
  ⟨by simpa only [pow_zero,pow_one,one_mul,mul_one] using hx⟩

omit H in theorem cols (hx : x ≤ n) : Grade B n u x 0 1 0 :=
  ⟨by simpa only [pow_zero,pow_one,one_mul,mul_one] using hx⟩

omit H in theorem dim (hx : x ≤ u^g) : Grade B n u x 0 0 g :=
  ⟨by simpa only [pow_zero,pow_one,one_mul,mul_one] using hx⟩
end Grade

open Lean Meta Elab Tactic in
elab "gradeBound " hh:term : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt := (← instantiateMVars (← goal.getType)).consumeMData
  unless tgt.isAppOf ``Grade do throwError "expected a graded estimate, got {tgt}"
  let args := tgt.getAppArgs
  let hh ← instantiateMVars (← elabTerm hh none)
  let rec go (fuel : Nat) (expr : Expr) : MetaM Expr := do
    let fuel+1 := fuel | throwError "expression too deep"
    let x := expr.consumeMData
    for decl in ← getLCtx do
      let td := (← instantiateMVars decl.type).consumeMData
      if td.isAppOf ``Grade then
        let a := td.getAppArgs
        if (← isDefEq a[0]! args[0]!) && (← isDefEq a[1]! args[1]!) && (← isDefEq a[2]! args[2]!) &&
            (← withReducible <| isDefEq a[3]! x) then
          return decl.toExpr
    if x.isAppOf ``OfNat.ofNat || x.isRawNatLit then
      let he ← mkDecideProof (← mkAppM ``LE.le #[x,mkNatLit 1000000000000])
      return ← mkAppM ``Grade.scalar #[hh,he]
    if x.isAppOf ``HAdd.hAdd then
      return ← mkAppM ``Grade.plus #[hh,← go fuel x.appFn!.appArg!,← go fuel x.appArg!]
    if x.isAppOf ``HMul.hMul then
      return ← mkAppM ``Grade.prod #[← go fuel x.appFn!.appArg!,← go fuel x.appArg!]
    if x.isAppOf ``HPow.hPow then
      return ← mkAppM ``Grade.raised #[← go fuel x.appFn!.appArg!,x.appArg!]
    throwError "no graded estimate for {x}"
  let hx ← go 100 args[3]!
  let proof ← mkAppOptM ``Grade.limit #[none, none, none, none, none, none, none,
    some args[4]!, some args[5]!,some args[6]!,some hh,some hx]
  replaceMainGoal (← goal.apply proof)

macro "estimate " hh:term : tactic => `(tactic|
  (gradeBound $hh
   all_goals first | decide | omega))

end WLMI.Skin.Long
