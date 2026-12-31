import NR53.ProjectMarks
import NR53.ReserveCost

/-! Coverage is available as soon as both names have been registered. Neither a previously missed rank nor an earlier zero observation imposes a restriction on the inquiry. -/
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
include w
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)

open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}

open Reserve
variable {q q' : Reserve.Index} {k : ℕ}

def ReadyAt (q : Reserve.Index) (i : Fin n) :=
  w.guide.active i ∨
  ∀ k < Reserve.count x.1.1.1.1.1.2 n i.val, Reserve.pair q (i.val+1) k

theorem ready_fan (g : Good q) (i : Fin n) :
    w.ReadyAt (fan x.1.1.1.1.1.2 n i.val q) i :=
  Or.inr fun _ e => fan_hit g e

theorem ready_more (h : More q q' k) (g : Good q) (e : w.ReadyAt q i) :
    w.ReadyAt q' i :=
  e.imp_right (fun p _ l => h.pair g (p _ l))

theorem side_of_row (j : Fin n) : w.dye j = true ↔ j.val < x.1.1.1.1.1.2 := by
  simp [dye,Skew.Hubs.side]

theorem at_pair (s : Output u x d) (h : More (seed x.1.1.1.1.1.2 d) q k)
    (l : w.ReadyAt q j) (r : w.ReadyAt q i) (b : w.dye j = true)
    (e : w.price j + w.price i = 0) : Reserve.pair q (j.val+1) (i.val+1) := by
  have a := (w.side_of_row j).mp b
  rcases l with p|p
  · rcases r with t|t
    · obtain ⟨z,y⟩ := w.stamp s b p t e
      have v := h.pair ((seed_more _ _).good good_base) (seed_hit y)
      rwa [Reserve.first,ite_eq_right a.ne] at v
    · apply Reserve.pair.flip
      apply t
      have v : x.1.1.1.1.1.2 ≤ n := w.state.root.data.bound
      unfold Reserve.count
      split <;> omega
  · exact p _ (by rw [Reserve.count,ite_eq_left a];exact Nat.succ_lt_succ i.isLt)

theorem covered (s : Output u x d) (h : More (seed x.1.1.1.1.1.2 d) q k)
    (l : w.ReadyAt q j) (r : w.ReadyAt q i) (a : w.Placed j z) (b : w.Placed i y)
    (e : z ⬝ᵥ w.current *ᵥ y ≠ 0) : Reserve.pair q (j.val+1) (i.val+1) := by
  obtain ⟨t,g⟩ := Placed.touch w a b e
  cases v : w.dye j
  · have f : w.dye i = true := by cases l : w.dye i <;> simp_all
    exact (w.at_pair s h r l f ((add_comm ..).trans g)).flip
  · exact w.at_pair s h l r v g

theorem source_covered (s : Output u x d) (h : More (seed x.1.1.1.1.1.2 d) q k)
    (l : w.ReadyAt q i) (a : w.Placed i z)
    (e : eqRow w.peel.family (hopBack x).1.1 ⬝ᵥ z ≠ 0) :
    Reserve.pair q 0 (i.val+1) := by
  rcases l with r|r
  · obtain ⟨b,t⟩ := Placed.named_source w s a r e
    have v := h.pair ((seed_more _ _).good good_base) (seed_hit t)
    simpa [Reserve.first] using v
  · exact (r _ (by unfold Reserve.count;split <;> omega)).flip

end Look
end NR53.Front
