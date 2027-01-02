import NR15.Tier.FoldSchedule
/-! Cost of all numeric operation coefficients and masks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

namespace Wave
variable {I : Type*} {u : I → Cabinet F} {t : I → ℕ}
  (p₀ : ∀ i, Level.Sound (t i) (u i))

open NR53.PartialMove

abbrev Pick (F : Type) := Book F × ℕ

theorem pay_makeOp (z : I → ℕ) :
    Paid F (fun i => (book (u i),z i)) (fun i => makeOp (book (u i)) (z i))
      (fun i => unit (u i)) := by
  let y := fun i => (book (u i),z i)
  have b : Budget (fun i => unit (u i)) := fun _ => unit_budget _
  have c : Fixed F (fun v : Pick F × ℕ =>
      if inFoot v.1.1 v.1.2 v.2 then
        flow v.1.1.1 v.2 (firstAt v.1.1.2 v.1.2) (lastAt v.1.1.2 v.1.2 + 1) else 0) := by
    have g : Fixed F fun v : Pick F × ℕ =>
        flow v.1.1.1 v.2 (firstAt v.1.1.2 v.1.2) (lastAt v.1.1.2 v.1.2 + 1) :=
      fixed_flow Fixed.var.fst.fst.fst Fixed.var.snd (by circuit) (by circuit)
    exact (show Fixed F (fun v : Pick F × ℕ => inFoot v.1.1 v.1.2 v.2) by circuit).branch g (.lit 0)
  have m : Fixed F (fun v : Pick F × ℕ =>
      if inFoot v.1.1 v.1.2 v.2 then (1:F) else 0) := by circuit
  have e : Fixed F (fun v : Pick F × Mem F × Mem F =>
      if headAt v.1.1.2 v.1.2 < Level.count v.1.1.1
      then byRow (headAt v.1.1.2 v.1.2) v.2.1 v.2.2
      else byCol (headAt v.1.1.2 v.1.2) v.2.2 v.2.1) := by circuit
  have a := Fixed.payTab (Level.fixed_width Fixed.var.fst.fst) (.lit 0) c y b
    (fun i => unit_width (u i))
  have d := Fixed.payTab (Level.fixed_width Fixed.var.fst.fst) (.lit 0) m y b
    (fun i => unit_width (u i))
  exact (Paid.input.pair (a.pair d)).thenFixed e b

include p₀ in
theorem pay_schedule :
    Paid F (fun i => (book (u i),queue (u i))) (fun i => schedule (u i))
      (fun i => Level.rate (u i)) := by
  apply pay_slots (z:=fun i => (book (u i),queue (u i))) (base:=nullOp F)
    (f:=fun i j => makeOp (book (u i)) (queue (u i) j)) p₀ (by circuit)
    (Fixed.var.fst.snd.fst.paid _ (fun _ => Level.rate_ge _))
  have e : Fixed F (fun v : (Book F × Mem ℕ) × ℕ => (v.1.1,v.1.2 v.2)) := by circuit
  exact (e.paid _ (fun _ => unit_budget _)).seq
    (pay_makeOp (u:=fun j : Tick (slots u) => u j.1) (fun j => queue (u j.1) j.2.val))

end Wave
end NR15.Tier.Fold
