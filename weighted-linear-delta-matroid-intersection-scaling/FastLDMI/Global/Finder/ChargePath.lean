import FastLDMI.Global.Finder.Past

/-! # Expenditure beyond a decrease of the large-node height -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

open Small Tower

theorem quiet_at (d : i ∈ D) (c : i ∈ C) :
    quiet D (line i C h τ) = [] := by
  induction τ generalizing C h with
  | point | pair => rfl
  | fork l g b a ih =>
    have m : (C ∩ D).Nonempty := ⟨i,mem_inter.mpr ⟨c,d⟩⟩
    rw [line,quiet,List.dropWhile_cons_of_pos (by simp [m])]
    exact ih _ (mem_filter.mpr ⟨c,rfl⟩)

theorem quiet_root (x : Store V K) (d : i ∈ D) (c : i ∈ C) :
    quiet D (path C x i) = [] := quiet_at d (mem_filter.mpr ⟨c,rfl⟩)

variable {α : Type} {xs ys : List α}

theorem enough (xs ys : List α) : ∃ n : ℕ, Loss n xs ys :=
  ⟨xs.length,Int.ofNat_nonneg _,by simp⟩

open scoped Classical in
def missing (xs ys : List α) : ℕ := Nat.find (enough xs ys)

theorem missing_spec (xs ys : List α) : Loss (missing xs ys) xs ys := by
  classical
  exact Nat.find_spec (enough xs ys)

theorem missing_le (a : Loss u xs ys) : (missing xs ys : ℤ) ≤ u := by
  classical
  have h : missing xs ys ≤ u.toNat :=
    Nat.find_min' (enough _ _) (by rwa [Int.toNat_of_nonneg a.1])
  have := a.1
  omega

def expend (n : ℕ) (D C : Finset V) (x y : Store V K) (i : V) : ℤ :=
  missing (quiet D (path C x i)) (path C y i) + Meter.above n C y i - Meter.above n C x i

theorem small_expend {w : Answer V K} (g : Scope r A P Q C (C ∩ D) h q L τ)
    (c : Correct r A P Q C (C ∩ D) h q L τ w)
    (b : C.card ≤ n) (p : i ∈ C) : expend n D C (tree h q τ) w.out i ≤ A := by
  unfold expend Meter.above
  rw [Meter.rank_too_large (Nat.lt_succ_of_le b),Meter.rank_too_large (Nat.lt_succ_of_le b),
    add_zero,sub_zero]
  by_cases d : i ∈ D
  · rw [quiet_root _ d p]
    exact missing_le (Loss.whole _ _ (Int.ofNat_nonneg _))
  exact missing_le (small g c inter_subset_right p (fun y => d (mem_inter.mp y).2))

end Path

end
end FastLDMI.Global.Finder
