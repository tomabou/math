import NR53.CountUpdate

/-! A release consumes a record exactly at its pivot. Other members
can be numerous but do not each need to be charged for that release. -/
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

section

include w
open Stages
open Phys.Roll Phys.Reader.Collect

theorem no_record (i) (h : w.guide.stage.level i ≠ 2) : i ∉ w.created :=
  fun y => h (mem_filter.mp y).2.2.1

theorem cooler (i) (h : w.guide.stage.level i ≠ 2) :
    scoreAt (Phys.Roll.layer (hopBack x)) i ≤ scoreAt (Phys.Roll.layer x) i := by
  simpa only [ite_eq_right (w.no_record i h),add_zero] using w.axis_leads i

theorem discharged (i) (g : w.opening (w.parts.ofAxis i))
    (b : w.guide.stage.pin i = i) :
    scoreAt (Phys.Roll.layer (hopBack x)) i < scoreAt (Phys.Roll.layer x) i := by
  have h : w.guide.stage.level i ≠ 2 := by have := w.shortening i g; omega
  have z := w.stored_leads i
  rw [ite_eq_right (w.no_record i h),add_zero] at z
  have e := ((w.peel.valid _).popped g).points.exists_at i rfl
  have t : (Pile.top (w.stored i)).2.1 = (w.peel.pin i).val :=
      ((w.peel.valid _).popped g).points.head i rfl
  change Pile.leads (piles n (hopBack x) i) i.val ((hopBack x).1.1.1.1.2.1 i.val) <
    Pile.leads (piles n x i) i.val (x.1.1.1.1.2.1 i.val)
  rw [w.state.root.data.hub,w.next.root.data.hub,
    show piles n (hopBack x) i = w.peel.pile i from w.registered.pop i]
  apply lt_of_lt_of_le _ z
  change Pile.leads (w.peel.pile i) i.val (w.peel.pin i).val < _
  rw [Peel.pile,ite_eq_left g,← t,Pile.leads_pop e,b,ite_eq_left rfl]
  exact Nat.lt_succ_self _

end

/-! Only an inactive pivot needs to retain the extra unit when it
becomes active. Reserve the unit also at every non-pivot which may
become an inactive pivot after an opening. -/
section

include w
open Stages
open Phys.Roll Phys.Reader.Collect

def due (i : Fin n) :=
  if w.guide.stage.level i = 2 then 0 else
    2*scoreAt (Phys.Roll.layer x) i +
    if w.guide.stage.pin i = i ∧ w.guide.stage.level i = 1 then 0 else 1

include v

theorem due_strict (i) (g : w.opening (w.parts.ofAxis i)) (b : w.guide.stage.pin i = i) :
    v.due i < w.due i := by
  have h := w.discharged i g b
  have l := w.shortening i g
  rw [due,due,l]
  split_ifs <;> omega

theorem settled (i) (g : ¬w.opening (w.parts.ofAxis i))
    (l : v.guide.stage.level i < 2) :
    v.guide.stage.pin i = w.guide.stage.pin i ∧ w.guide.stage.level i ≤ v.guide.stage.level i := by
  obtain ⟨p,d⟩ := (w.arrives.joins v.prefer).locked i l
  exact ⟨p.trans (w.reveals.keep i g),le_trans (le_of_eq (ite_eq_right g).symm) d⟩

theorem due_le (i) : v.due i ≤ w.due i := by
  by_cases h : v.guide.stage.level i = 2
  · rw [due,ite_eq_left h];exact Nat.zero_le _
  have l := v.guide.stage.max i
  have r : w.guide.stage.level i ≠ 2 := mt (w.grows v i) h
  have b := w.cooler i r
  by_cases y : w.guide.stage.pin i = i
  · by_cases e : w.opening (w.parts.ofAxis i)
    · exact (w.due_strict v i e y).le
    obtain ⟨m,d⟩ := w.settled v i e (by omega)
    rw [due,due,ite_eq_right h,ite_eq_right r,m,y]
    simp only [true_and]
    split_ifs <;> omega
  rw [due,due,ite_eq_right h,ite_eq_right r,ite_eq_right (mt And.left y)]
  split <;> omega

end

end Look

end NR53.Front
