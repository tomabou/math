import FastLDMI.Platter.Choice
import FastLDMI.Platter.Panel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {m : V → V} {h i j : V} {H : Finset V}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
open Numeric.Dispatch Global.Finder.Plate LDMI.Check
variable {w g a₀ : ℕ} {useTies : Bool}

theorem mass (s : Surface P All x L) (f : Fintype.card V ≤ N)
    (p : H ⊆ sons univ x.m) (u : H.Nonempty) :
    ∃ i ∈ H, H.card * (part univ x.m i).card ≤ N := by
  obtain ⟨i,r,v⟩ := exists_min_image H (fun i => (part univ x.m i).card) u
  have s' : Surface P (Isle.inside univ) x L := by rwa [all_eq]
  refine ⟨i,r,?_⟩
  calc
    _ = ∑ j ∈ H, (part univ x.m i).card := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ j ∈ H, (part univ x.m j).card := sum_le_sum v
    _ ≤ ∑ j ∈ sons univ x.m, (part univ x.m j).card := sum_le_sum_of_subset p
    _ ≤ N := by rw [partition s',card_univ];exact f

private theorem large_bound (p : 0 < N) (r : c*b ≤ N) (s : ¬(b^2 ≤ N*g ∧ b^2*g ≤ N^2)) :
    c^2*g ≤ N ∨ c^2 ≤ g := by
  have v : c^2*b^2 ≤ N^2 := by rw [← mul_pow];exact Nat.pow_le_pow_left r _
  by_cases y : b^2 ≤ N*g
  · right
    have z := (lt_of_not_ge fun e => s ⟨y,e⟩).le
    apply Nat.le_of_mul_le_mul_left _ (pow_pos p 2)
    calc
      _ ≤ b^2*g*c^2 := Nat.mul_le_mul_right _ z
      _ = c^2*b^2*g := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ v
  left
  apply Nat.le_of_mul_le_mul_left _ p
  calc
    _ = c^2*(N*g) := by ring
    _ ≤ c^2*b^2 := Nat.mul_le_mul_left _ (le_of_not_ge y)
    _ ≤ N^2 := v
    _ = _ := sq N

theorem at_range (s : Surface P All x L) (p : 0 < N) (f : Fintype.card V ≤ N)
    (u : (4*N)^7 < g^40) (j : Slots V) :
    Compressed.Range j (4*N) g (large true N g x.m).card := by
  let H := large true N g x.m
  have a : H.card^2*g ≤ N ∨ H.card^2 ≤ g := by
    rcases eq_empty_or_nonempty H with t|t
    · left; simp [t]
    obtain ⟨i,h,w⟩ := mass s f (show H ⊆ sons univ x.m from filter_subset ..) t
    exact large_bound p w (fun l => (mem_filter.mp h).2 ⟨rfl,u,l⟩)
  right
  rcases le_total (4*N) (g^2) with t|t
  · right
    refine ⟨t,a.elim (fun h => ?_) id⟩
    have y : 0 < g := Nat.pos_of_ne_zero fun z => by rw [z] at t; simp at t;omega
    exact Nat.le_of_mul_le_mul_right (h.trans (by rw [← sq];omega)) y
  left
  refine ⟨t,a.elim (fun q => q.trans (by omega)) (fun h => ?_)⟩
  exact (Nat.mul_le_mul_right _ h).trans ((sq g).symm.le.trans t)

end
end FastLDMI.Platter
