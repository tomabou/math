import NR53.CountTies
import NR53.CountHead

/-! A logical push is charged at the pivot alone. Pop and length
changes on the same trajectory never increase the count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
include w
open Stages

open Phys.Roll Phys.Reader.Collect

theorem stored_leads (i : Fin n) :
    Pile.leads (w.stored i) i.val (w.guide.stage.pin i).val ≤
      Pile.leads (piles n x i) i.val (Wedge.home R i).val + if i ∈ w.created then 1 else 0 := by
  rw [stored,Save.record]
  split
  next e =>
    have b : Wedge.home R i = w.guide.stage.pin i := (e.2 i rfl).1
    rw [Pile.leads_resize,b]
    exact Nat.le_add_right _ _
  next g =>
    rw [Save.update]
    split
    next l =>
      rw [Pile.leads_add]
      change Pile.leads (piles n x i) i.val (Wedge.home R i).val + _ ≤ _
      simp only [created,mem_filter,mem_univ,true_and,l,g,not_false_eq_true,and_true,
        Fin.val_inj,le_refl]
    next l =>
      have e : ¬ w.res.full ((startHubs R x.1.1).ofAxis i) := mt (w.guide.hot i).mpr l
      have b : w.guide.stage.pin i = Wedge.home R i := ite_eq_right e
      rw [b]
      split
      · rw [Pile.leads_resize];exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _

theorem axis_leads (i : Fin n) :
    scoreAt (Phys.Roll.layer (hopBack x)) i ≤ scoreAt (Phys.Roll.layer x) i + if i ∈ w.created then 1 else 0 := by
  change Pile.leads (piles n (hopBack x) i) i.val ((hopBack x).1.1.1.1.2.1 i.val) ≤
    Pile.leads (piles n x i) i.val (x.1.1.1.1.2.1 i.val) + _
  rw [w.state.root.data.hub,w.next.root.data.hub,
    show piles n (hopBack x) i = w.peel.pile i from w.registered.pop i]
  apply le_trans _ (w.stored_leads i)
  change Pile.leads (w.peel.pile i) i.val (w.peel.pin i).val ≤ _
  rw [Peel.pile]
  split
  next g =>
    have z : (Pile.top (w.stored i)).2.1 = (w.peel.pin i).val :=
      ((w.peel.valid _).popped g).points.head i rfl
    rw [← z]
    exact Pile.leads_down ..
  next g =>
    have z : w.peel.pin i = w.guide.stage.pin i := (w.peel.trivial i g).2.1
    rw [z]

end Look
end NR53.Front
