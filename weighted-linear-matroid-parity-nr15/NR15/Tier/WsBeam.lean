import NR15.Tier.WsForce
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
variable {w : Fin n}

theorem beam (h : Segment u color o b w) : Beam u o (Repair.center w (u.columns o b)) := by
  have start : u.top o = w := h.same 0 h.positive
  have low (i) (c : i ∈ u.zone o) (r : i ≠ w) (k : Fin b)
      (t : u.columns o b k i ≠ 0) : 2*u.now o k.val ≤ u.price o i - u.price o w := by
    have j := (h.eligible k t).2.2
    have z := (h.in_zone h.positive).mp c
    have d : u.delay o b i = 0 := by
      rw [Route.delay,Nat.eq_zero_of_le_zero z,Route.now_zero]
    rw [outerPrices,ite_eq_left rfl,outerPrices,ite_eq_right r,d] at j
    change u.price o w + u.now o k.val ≤ u.price o i - (u.now o k.val - 0) at j
    omega
  constructor
  · simp [start,Repair.center,summed,h.no_pivot]
  · intro i c z
    rw [start]
    by_cases r : i = w
    · rw [r]
    have v : summed (u.columns o b) i ≠ 0 := by
      simpa [Repair.center,Pi.single_eq_of_ne r] using z
    obtain ⟨k,_,t⟩ := exists_ne_zero_of_sum_ne_zero v
    have := low i c r k t
    have := u.now_nonneg o k.val
    omega
  intro i c r g
  rw [start] at r g
  simp only [Repair.center,Pi.add_apply,Pi.single_eq_of_ne r,zero_add,summed]
  let t : Fin b := ⟨0,h.positive⟩
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rfl
  intro k _ e
  by_contra x
  have y := low i c r k x
  have q : 0 < k.val := Nat.pos_of_ne_zero (fun v => e (Fin.ext v))
  have p := u.now_mono o (show 0+1 ≤ k.val from q)
  rw [u.now_next,u.now_zero,Nat.add_zero] at p
  omega

end NR15.Vote
