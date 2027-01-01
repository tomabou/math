import FastLDMI.Tier.Sectional.Groups
import FastLDMI.Rebuild.Join

/-! # Principal contacts before and after merging groups -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r q' r' p s : I → ℤ} {l : ℤ}

variable {g f : I → J}


def diagonal (g : I → J) (X : Matrix I I K) : Matrix I I K :=
  Matrix.of fun i j => if g i = g j then X i j else 0

def enter (g f : I → J) (X : Matrix I I K) := diagonal f X - diagonal g X

def remainder (g : I → J) (X : Matrix I I K) := X - diagonal g X

theorem diagonal_in (a : g i = g j) (X : Matrix I I K) : diagonal g X i j = X i j :=
  if_pos a

theorem diagonal_out (a : g i ≠ g j) (X : Matrix I I K) : diagonal g X i j = 0 :=
  if_neg a

theorem aligned_diagonal (g : I → J) (X : Matrix I I K) : Aligned g (diagonal g X) := by
  intro i j n
  by_contra t
  exact n (diagonal_out t _)

theorem diagonal_alt (g : I → J) (a : Alt X) : Alt (diagonal g X) := by
  constructor
  · intro i; rw [diagonal_in rfl,a.diag]
  intro i j
  by_cases t : g i = g j
  · rw [diagonal_in t,diagonal_in t.symm,a.skew]
  rw [diagonal_out t,diagonal_out (Ne.symm t),neg_zero]

theorem alt_sub (a : Alt X) (b : Alt Y) : Alt (X-Y) := by
  rw [sub_eq_add_neg]
  exact Frontier.alt_sum a (alt_neg b)

theorem enter_alt (g f : I → J) (a : Alt X) : Alt (enter g f X) :=
  alt_sub (diagonal_alt _ a) (diagonal_alt _ a)

theorem remainder_alt (g : I → J) (a : Alt X) : Alt (remainder g X) :=
  alt_sub a (diagonal_alt _ a)

theorem enter_between (w : Merges g f) (X : Matrix I I K) : Between g (enter g f X) := by
  intro i j t
  rw [enter,Matrix.sub_apply,diagonal_in (w t),diagonal_in t,sub_self]

theorem remainder_between (g : I → J) (X : Matrix I I K) : Between g (remainder g X) := by
  intro i j t
  rw [remainder,Matrix.sub_apply,diagonal_in t,sub_self]

theorem diagonal_left (h : Aligned g X) (Y : Matrix I I K) :
    diagonal g (X*Y) = X * diagonal g Y := by
  ext i j
  by_cases v : g i = g j
  · rw [diagonal_in v]
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    by_cases y : X i k = 0
    · rw [y,zero_mul,zero_mul]
    rw [diagonal_in ((h y).symm.trans v)]
  rw [diagonal_out v]
  symm
  refine sum_eq_zero fun k _ => ?_
  dsimp only
  by_cases y : X i k = 0
  · rw [y,zero_mul]
  rw [diagonal_out (show g k ≠ g j from fun p => v ((h y).trans p)),mul_zero]

theorem diagonal_right (h : Aligned g Y) (X : Matrix I I K) :
    diagonal g (X*Y) = diagonal g X * Y := by
  ext i j
  by_cases v : g i = g j
  · rw [diagonal_in v]
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    by_cases y : Y k j = 0
    · rw [y,mul_zero,mul_zero]
    rw [diagonal_in (v.trans (h y).symm)]
  rw [diagonal_out v]
  symm
  refine sum_eq_zero fun k _ => ?_
  dsimp only
  by_cases y : Y k j = 0
  · rw [y,mul_zero]
  rw [diagonal_out (show g i ≠ g k from fun p => v (p.trans (h y))),zero_mul]

theorem diagonal_change (h : Aligned g X) (Y : Matrix I I K) :
    diagonal g (Table.inBasis X Y) = Table.inBasis X (diagonal g Y) := by
  unfold Table.inBasis
  rw [diagonal_right h.inverse,diagonal_left h.inverse.transpose]

theorem Between.remove (a : Between g X) (z : Grouped g F) (u : Iso F)
    (p : Preserves q r (slide X * F)) :
    Preserves q r F ∧ Respects (-q) q X := by
  have w : Preserves q r F := by
    refine ⟨u,?_⟩
    intro i j n
    apply p.filtered (i:=i) (j:=j)
    have t := z n
    have y (k : I) (v : F (inl k) j ≠ 0) :
        X (slot i) k = 0 := a _ _ (t.trans (z v).symm)
    have d (k : I) : X (slot i) k * F (inl k) j = 0 := by
      by_cases b : F (inl k) j = 0
      · rw [b,mul_zero]
      rw [y k b,zero_mul]
    rw [Matrix.mul_apply,Fintype.sum_sum_type]
    cases i with
    | inl i => simpa [slide,Matrix.one_apply] using n
    | inr i =>
      have w (k : I) : X i k * F (inl k) j = 0 := d k
      simpa [slide,Matrix.one_apply,w] using n
  exact ⟨w,(slide_filter ..).mp (Preserves.left p w rfl).filtered⟩


end
end FastLDMI.Tier.Sectional
