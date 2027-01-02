import NR15.Tier.WsForce
import NR15.Tier.WkAltitude
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

variable {Y Y' : Type} {u : Route F n Y} {v : Route F n Y'} {f : Fin n → F}
  {color : Fin n → Bool} {P : Fin n → ℤ} {c : ℤ}
set_option maxHeartbeats 1200000
open NR15.Radius
variable [NeZero n]
variable {f' : Fin n → F} {r : (Fin n → F) → F} {w : Fin n}


theorem joint_crown (q : RunsTo u color m) (g : k ≤ m)
    (h : u.owner k i = u.owner k j) :
    crown u m i k = crown u m j k := by
  induction m with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero g
    simp [crown]
  | succ m ih =>
    rcases eq_or_lt_of_le g with rfl|s
    · simp [crown]
    have t := join_after q (show k ≤ m from Nat.le_of_lt_succ s) (Nat.le_succ m) h
    have v := q m (Nat.lt_succ_self _)
    have y : i ∈ u.zone m ↔ j ∈ u.zone m := ⟨v.closed _ _ t,v.closed _ _ t.symm⟩
    have d := ih (fun x e => q x (Nat.lt_succ_of_lt e)) (Nat.le_of_lt_succ s)
    rw [crown,crown,u.tall_next,u.tall_next,y]
    rw [crown,crown] at d
    omega

def Guard (u : Route F n Y) (m k : ℕ) (f : Fin n → F) (c : ℤ) :=
  ∀ i, f i ≠ 0 → c ≤ u.price k i + crown u m i k

theorem guard_previous (q : RunsTo u color m) (s : k < m)
    (h : Guard u m (k+1) f c) :
    Guard u m k (changeAt (u.top k) (u.col k) *ᵥ f) c := by
  have z := q _ s
  intro i a
  rw [change_vector] at a
  by_cases b : i ∈ u.zone k
  · by_cases d : f i ≠ 0
    · have y := h _ d
      rw [z.costs,ite_eq_left b,Wedge.stretch,crown,u.tall_next,ite_eq_left b] at y
      rw [crown]
      split at y <;> omega
    have d' := not_not.mp d
    rw [d',zero_add] at a
    have j := h _ (right_ne_zero_of_mul a)
    have g := (z.support _ (left_ne_zero_of_mul a)).2.2
    rw [z.costs,ite_eq_left z.held,Wedge.stretch,ite_eq_left rfl] at j
    rw [joint_crown q s ((z.join _ _).mpr (.inr ⟨z.held,b⟩)),crown,u.tall_next,ite_eq_left b] at j
    rw [crown]
    omega
  have w : u.col k i = 0 := by_contra fun t => b (z.support _ t).1
  rw [w,zero_mul,add_zero] at a
  have d := h _ a
  rwa [z.costs,ite_eq_right b,crown,u.tall_next,ite_eq_right b,add_zero] at d

end NR15.Vote
