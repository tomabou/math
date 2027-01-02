import NR15.Flag.TorchGrid
/-! Count ancestor/descendant/axis incidences on the actual
directory. No numerical bound on persistent register IDs is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Torch
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered Ordered.Pale
open Fold.Wave

open NR53.Skew NR53.Skew.Hubs
variable {x : Cabinet F} {s : Fin N → ℤ} {E : Pullback F N}
    {u v : ℕ} {j₀ i₀ : Fin N} {P : Page F} {S : Finset (Fin N)}
    {α : Fin N → ℕ} {ξ : Mem ℕ} {V : Mem F} {φ : Dual F (Fin N → F)}

open NR15.Tier.Fold (Slot Core Body top bot hub)
variable {q q₀ q₁ q₂ : Slot x} {p₀ : Level.Sound N x}


theorem sum_code (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (2*m), f i =
      ∑ i : Fin m, (f (code i.val false) + f (code i.val true)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (code i false) + f (code i true))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ
        (fun i => f (code i false) + f (code i true))]
    simp [code,add_assoc]

def bound (m n L : ℕ) := 2*(m*(m+1) + (n*L)*(2*L+1))

theorem body_sum {L : ℕ} (v : ∀ i, #(Ridge.height p₀ i) ≤ L) :
    ∑ q, #(Body p₀ q) ≤ N * L := by
  have e : ∑ q, #(Body p₀ q) = ∑ i, #(Ridge.height p₀ i) := by
    simp only [Ridge.height,card_filter]
    rw [sum_comm (s:=univ (α:=Fin N))]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [e]
  simpa using sum_le_sum (s:=univ) (fun i _ => v i)

namespace Certified
variable {B : Plan F} (b : Certified x s E p₀ B)
include b
theorem work_le {L : ℕ} (e : ∀ i, #(Ridge.height p₀ i) ≤ L) :
    work (B,ξ) ≤ bound (size B) N L := by
  have p (q : Slot x) (c : Bool) :
      width ((B,ξ),code q.val c) + 1 ≤
        size B+1 + #(Body p₀ q)*(2*L+1) := by
    apply (Nat.add_le_add_right (b.width_le e) 1).trans
    exact le_of_eq (by ring)
  let f := fun q : Slot x => size B+1 + #(Body p₀ q)*(2*L+1)
  have y : ∑ q, f q ≤ size B * (size B+1) + (N*L)*(2*L+1) := by
    simp only [f,sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_univ]
    rw [show Fintype.card (Slot x) = size B by rw [b.length];simp [Slot]]
    rw [← mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (body_sum e)) _
  unfold work bound
  change ∑ i ∈ range (2*size B), (width ((B,ξ),i)+1) ≤ _
  conv_lhs => rw [b.length,sum_code]
  apply le_trans _ (Nat.mul_le_mul_left 2 y)
  rw [two_mul,← sum_add_distrib]
  exact sum_le_sum fun q _ => Nat.add_le_add (p q false) (p q true)

end Certified
end NR15.Flag.Aux.Torch
