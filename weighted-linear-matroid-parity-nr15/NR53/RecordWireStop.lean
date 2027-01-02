import NR53.RecordWireData
import NR53.EchoRising
import NR53.PulseLevel

/-! Convert a strictly approaching equality to a journal contact and recover coordinate bounds for every stored address. -/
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
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}
open Pulse.Journal EchoCheck

theorem journal_contact {Q V : Alarm.Axis} (l : a < rows u) (r : t < Alarm.cols u)
    {k : ℕ} (p : 0 < k) (h : V true a + V false t < 0)
    (g : flow Q V k true a + flow Q V k false t = 0) : Touch u Q V k a t := by
  refine ⟨l,r,?_,h,g⟩
  simp only [flow,move] at g
  rw [add_add_add_comm,← mul_add] at g
  have m := mul_neg_of_pos_of_neg (show (0:ℤ) < k by exact_mod_cast p) h
  omega

theorem sitesOK (s : Output u x d) : SitesOK (armed x) d := by
  intro k hk
  let e := d.2 k
  have b : named d (Alarm.row e) (Alarm.col e) := by
    refine ⟨e.1,k,hk,?_⟩
    change e = _
    generalize e = z
    rcases z with ⟨_ | _,j,i⟩ <;> rfl
  have l := (s.2 _ _).mp b
  obtain ⟨l,r,_⟩ := l
  rw [s.1.1] at l
  exact ⟨Nat.le_of_lt_succ l,r.trans_eq s.1.2⟩

/-! The complete event listing at a stop without openings covers every approaching equality, including entries of the virtual row. -/
section

include w

theorem loaded (s : Output u x d) (z : EchoCheck.closed (climb x) = true) :
    Pulse.Journal.Covers (armed (hopBack x)) (tap (contact x) n) d := by
  have l := w.state.root.data
  have g (i : Fin n) : (tap (contact x) n i.val).2 = w.guide.velocity i := by
    rw [tap,tab_in _ _ i.isLt];exact w.view.speed i
  rw [EchoCheck.no_open (l.bound.trans_eq l.length.symm) z]
  refine ⟨sitesOK (x:=x) s,?_,?_⟩
  · intro i h t q
    let k : Fin n := ⟨i,h.trans_eq l.length⟩
    obtain ⟨a,b,c⟩ := w.at_base s.1
    obtain ⟨m,r,e⟩ := w.at_column s.1 k
    apply (s.2 _ _).mpr
    refine journal_contact a m w.pos ?_ ?_
    · rw [c,e,← g k]
      change -1 + (tap (contact x) n i).2 < 0
      omega
    rw [b,r,← w.priced]
    exact q
  intro j hj i h t q
  let k : Fin n := ⟨i,h.trans_eq l.length⟩
  let y : Fin n := ⟨j,hj.trans_le l.bound⟩
  obtain ⟨a,b,c⟩ := w.at_row s.1 (j:=y) (decide_eq_true (small_mem.mpr hj))
  obtain ⟨m,r,e⟩ := w.at_column s.1 k
  apply (s.2 _ _).mpr
  refine journal_contact a m w.pos ?_ ?_
  · rw [c,e,← g k,← g y]
    exact t
  rw [b,r,← w.priced]
  exact q

end

/-! At any stop with no opening, failure forces a strict decrease in the stage potential. Success gives the new map with support limited to journal endpoints. -/
section

def corrections (x : Cabinet F) (d : Alarm.Record) :=
  outcome (armed (hopBack x)) (tap (contact x) x.1.1.1.1.1.1) d

include w

theorem read_corrections (s : Output u x d) (z : EchoCheck.closed (climb x) = true)
    (h : (corrections x d).1 = true) :
    Pulse.Reading (armed (hopBack x)) (tap (contact x) n)
      (Pulse.Journal.reply (corrections x d).2) := by
  let : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  rw [corrections,w.state.root.data.length] at h ⊢
  exact observe (powered w.next) (cached w.view) (transfer w z) (increasing w z) (w.loaded s z) h

include v

theorem no_decline (s : Output u x d) (l : v.pulseBase = w.pulseBase) :
    EchoCheck.closed (climb x) = true ∧ (corrections x d).1 = true := by
  obtain ⟨z,e⟩ := (w.pulseBase_step v).2 l
  rw [corrections,w.state.root.data.length]
  exact ⟨z,Pulse.Journal.enough (powered w.next) (cached w.view) (transfer w z) (increasing w z)
    (w.loaded s z) e⟩

theorem fact_at (s : Output u x d) (z : EchoCheck.closed (climb x) = true)
    (h : (corrections x d).1 = true) (i : Fin n) :
    v.guide.coeff i = (corrections x d).2 i.val := by
  have f := (w.read_corrections s z h).fact _ (i.isLt.trans_eq v.state.root.data.length.symm)
  exact (v.view.value i).symm.trans f

end

end Look

end NR53.Front
