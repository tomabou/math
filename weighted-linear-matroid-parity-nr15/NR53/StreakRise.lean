import NR53.StreakHead
import NR53.CountUpdate
import NR53.StreakPay

/-! A new run consumes a single charge at its pivot, even for a simultaneous update at all axes. -/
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

def newPins := univ.filter (fun i => w.guide.stage.pin i = i ∧
    w.guide.stage.level i = 2 ∧ ¬Save.Fused w.guide (w.guide.toHead i) ∧
      ((piles n x i).2.1 = 0 ∨ Wedge.home R i ≠ i))
theorem stored_runs (i : Fin n) :
    Pile.streaks (w.stored i) i.val (w.guide.stage.pin i).val ≤
      Pile.streaks (piles n x i) i.val (Wedge.home R i).val + if i ∈ w.newPins then 1 else 0 := by
  rw [stored,Save.record]
  split
  next e =>
    have b : Wedge.home R i = w.guide.stage.pin i := (e.2 i rfl).1
    rw [Pile.runs_resize,b]
    exact Nat.le_add_right _ _
  next g =>
    rw [Save.update]
    split
    next l =>
      rw [Pile.runs_add]
      change Pile.streaks (piles n x i) i.val (Wedge.home R i).val + _ ≤ _
      have q : Wedge.home (startHubs R x.1.1) i = Wedge.home R i := rfl
      simp [newPins,l,g,Fin.val_inj,q]
    next l =>
      have e : ¬ w.res.full ((startHubs R x.1.1).ofAxis i) := mt (w.guide.hot i).mpr l
      have b : w.guide.stage.pin i = Wedge.home R i := ite_eq_right e
      rw [b]
      split
      · rw [Pile.runs_resize];exact Nat.le_add_right _ _
      · exact Nat.le_add_right _ _

theorem axis_runs (i : Fin n) :
    runsAt (Phys.Roll.layer (hopBack x)) i ≤ runsAt (Phys.Roll.layer x) i + if i ∈ w.newPins then 1 else 0 := by
  change Pile.streaks (piles n (hopBack x) i) i.val ((hopBack x).1.1.1.1.2.1 i.val) ≤
    Pile.streaks (piles n x i) i.val (x.1.1.1.1.2.1 i.val) + _
  rw [w.state.root.data.hub,w.next.root.data.hub,
    show piles n (hopBack x) i = w.peel.pile i from w.registered.pop i]
  apply le_trans _ (w.stored_runs i)
  change Pile.streaks (w.peel.pile i) i.val (w.peel.pin i).val ≤ _
  rw [Peel.pile]
  split
  next g =>
    have z : (Pile.top (w.stored i)).2.1 = (w.peel.pin i).val :=
      ((w.peel.valid _).popped g).points.head i rfl
    rw [← z]
    exact Pile.runs_down ..
  next g =>
    have z : w.peel.pin i = w.guide.stage.pin i := (w.peel.trivial i g).2.1
    rw [z]

theorem more_runs :
    runs n (Phys.Roll.layer (hopBack x)) ≤ runs n (Phys.Roll.layer x) + w.newPins.card := by
  have e := sum_le_sum (s:=univ) (fun i _ => w.axis_runs i)
  simpa [runs,sum_add_distrib] using e

end

/-! A hot axis, once occupied, remains occupied throughout the walk. A new run either claims such an axis or pays from a change of the hot partition. -/
section

include w
open Stages
open Phys.Roll Phys.Reader.Collect

def occupied := univ.filter (fun i =>
  w.guide.stage.level i = 2 ∧ 0 < (piles n (hopBack x) i).2.1)

def runCredit := w.guide.stage.hotOnly.credit + (n - w.occupied.card)

theorem occupied_le : w.occupied.card ≤ n := by
  simpa only [Fintype.card_fin] using card_le_univ w.occupied

theorem credit_le : w.runCredit ≤ 7*n := by
  have g := w.guide.stage.hotOnly.bound
  rw [Fintype.card_fin] at g
  unfold runCredit
  omega

theorem hot_height (i : Fin n) (y : w.guide.stage.level i = 2) :
    (piles n (hopBack x) i).2.1 =
      if Save.Fused w.guide (w.guide.toHead i) then (piles n x i).2.1 else (piles n x i).2.1 + 1 := by
  rw [show piles n (hopBack x) i = w.peel.pile i from w.registered.pop i,
    Peel.pile,ite_eq_right (w.closed _ y),stored,Save.record]
  split
  · rfl
  rw [Save.update,ite_eq_left y]
  rfl

include v

theorem still_here : w.occupied ⊆ v.occupied := by
  intro i b
  obtain ⟨m,h,g⟩ := mem_filter.mp b
  have t := w.grows v i h
  refine mem_filter.mpr ⟨m,t,?_⟩
  rw [v.hot_height _ t]
  split <;> omega

theorem pays_runs : v.newPins.card + v.runCredit ≤ w.runCredit := by
  have a := (Stage.hot_joins w.stays (w.arrives.joins v.prefer)).charge
    (w.still_here v) v.newPins
  have c (i) (h : i ∈ v.newPins) : v.guide.stage.hotOnly.pin i = i ∧
      (v.guide.stage.hotOnly.Same w.guide.stage.hotOnly i → i ∈ v.occupied \ w.occupied) := by
    obtain ⟨m,p,t,u,r⟩ := mem_filter.mp h
    have b : v.guide.stage.hotOnly.pin i = i := (ite_eq_left t).trans p
    refine ⟨b,fun e => mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,t,?_⟩,?_⟩⟩
    · rw [v.hot_height _ t,ite_eq_right u]
      omega
    · intro g
      obtain ⟨_,k,z⟩ := mem_filter.mp g
      have y : Wedge.home w.peel.hubs i = w.guide.stage.pin i := (w.stays i k).1
      have j := (ite_eq_left k : w.guide.stage.hotOnly.pin i = w.guide.stage.pin i)
      exact r.elim z.ne' (fun x => x (y.trans (j.symm.trans (e.1.symm.trans b))))
  have := a c
  have := w.occupied_le
  have := v.occupied_le
  unfold runCredit
  omega

end

end Look

end NR53.Front
