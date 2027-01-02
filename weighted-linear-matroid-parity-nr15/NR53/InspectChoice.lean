import NR53.PinOrder
import NR53.SlimGauge
import NR53.Survey

/-! The rule used by the actual root scan on its old and new scalar hub arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] [Fintype H] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {i j : Fin n} {y : Drive F}
namespace Inspection
variable (w : Inspection R y) {a : w.guide.Heads} {k : H}
include w

def block (a : w.guide.Heads) : Set H := {k | w.res.together (R.ofAxis a.val) k}

theorem self (a : w.guide.Heads) : R.ofAxis a.val ∈ w.block a := w.res.eqv.refl _

theorem joins : w.parts.ofAxis i = a ↔ R.ofAxis i ∈ w.block a := Guide.into

theorem old_to_new : (later y).1.1.2.1 i.val = a.val.val ↔ R.ofAxis i ∈ w.block a := by
  rw [w.next.data.hub,← w.joins]
  change (w.guide.toHead i).val.val = a.val.val ↔ w.guide.toHead i = a
  exact ⟨fun h => Subtype.ext (Fin.ext h),fun h => congrArg (fun a : w.guide.Heads => a.val.val) h⟩

theorem marked (sl : Front.sparse R y.1.1) (cl : R.NoInside D.B)
    (t : w.res.full (R.ofAxis a.val)) (m : k ∈ w.block a) (h : R.Broad k)
    (z : ∀ i, R.ofAxis i ∈ w.block a → i.val < y.1.1.1.2 → R.ofAxis i = k) :
    a.val = R.hub k ∨ ((R.hub k).val < y.1.1.1.2 ∧ ¬a.val.val < y.1.1.1.2) := by
  have cl₀ : (startHubs R y).NoInside (trimmed D y.1.2).B := by
    intro i j e
    rw [trim_at,cl _ _ e,ite_self]
  have u := guided_sticky w.root.lit w.view
  let γ := side (small n (litData y).1.2)
  have r (i : Fin n) : γ i = true ↔ i.val < (litData y).1.2 := by simp [γ,side,small]
  have d := u.retain (γ:=γ) (a₀:=a) sl r w.root.lit.color w.root.lit.mono cl₀ t m ⟨h.two⟩
    (fun i e v => z _ e ((r i).mp v))
  exact d.imp_right (fun e => ⟨(r _).mp e.1,fun b => Bool.false_ne_true (e.2.symm.trans ((r _).mpr b))⟩)

end Inspection

end NR53.Front
