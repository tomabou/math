import Rank2.Forest.Tiles

/-! Block projectors and their ranks. -/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest
open Matrix Pencil Transfer

variable {I J T H K K' : Type} [Field K] [Field K'] [Fintype T]
    {m : ℕ}

def count (s : Support m) : ℕ := (Finset.univ.filter fun i => s i).card

def Inside (s d : Support m) : Prop := ∀ i, s i = true → d i = true

def Apart (s d : Support m) : Prop := ∀ i, s i = true → d i = false

theorem Apart.symm {s d : Support m} (h : Apart s d) : Apart d s := by
  intro i hi
  cases hs : s i
  · rfl
  · exact False.elim (by simp [h i hs] at hi)

def mask (s : Support m) (K : Type) [Field K] : Matrix (Line m) (Line m) K :=
  Matrix.diagonal fun q => if s q.1 then 1 else 0

@[simp] theorem mask_map (s : Support m) (f : K →+* K') :
    (mask s K).map f = mask s K' := by
  ext i j
  by_cases hij : i = j
  · subst j
    cases h : s i.1 <;> simp [mask,h]
  · simp [mask,hij]

@[simp] theorem mask_mul {s : Support m} (M : Matrix (Line m) J K) (i j) :
    (mask s K * M) i j = if s i.1 then M i j else 0 := by
  cases h : s i.1 <;> simp [mask, Matrix.diagonal_mul,h]

@[simp] theorem mul_mask {s : Support m} (M : Matrix I (Line m) K) (i j) :
    (M * mask s K) i j = if s j.1 then M i j else 0 := by
  cases h : s j.1 <;> simp [mask, Matrix.mul_diagonal,h]

@[simp] theorem mask_idem (s : Support m) : mask s K * mask s K = mask s K := by
  ext i j
  rw [mask_mul]
  cases h : s i.1 <;> simp [mask,h,Matrix.diagonal_apply]

theorem mask_orth {s d : Support m} (h : Apart s d) : mask s K * mask d K = 0 := by
  ext i j
  rw [mask_mul]
  cases hs : s i.1
  · simp
  · simp [mask,Matrix.diagonal_apply,h i.1 hs]

theorem rank_mask (s : Support m) : (mask s K).rank = 2 * count s := by
  classical
  rw [mask, Matrix.rank_diagonal, Fintype.card_subtype, Finset.card_filter,
    count, Finset.card_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hs : s i <;> simp [hs]

theorem mask_displacement {s d : Support m} (t : Fin m → K) (h : Inside d s) :
    mask d (FunctionField m K) * displacement s t = displacement d t := by
  ext i j
  rw [mask_mul]
  by_cases hij : i = j
  · subst j
    cases hd : d i.1
    · simp [displacement,scales,masked,generic,hd]
    · simp [displacement,scales,masked,generic,hd,h _ hd]
  · simp [displacement,scales,hij]

theorem mask_comm (s d : Support m) (t : Fin m → K) :
    mask d (FunctionField m K) * displacement s t =
      displacement s t * mask d (FunctionField m K) := by
  ext i j
  rw [mask_mul,mul_mask]
  by_cases hij : i = j
  · subst j
    rfl
  · simp [displacement,scales,hij]

end Rank2.Forest
