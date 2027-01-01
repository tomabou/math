import FastLDMI.Tier.Rectangular.Apply

/-! # Exact sparse updates, and agreement on a designated part of a table -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Rectangular
open Polar Polar.Frontier Pulse
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K]
    {A B : Matrix I I K} {s t : List I} {r z : I → K}
    {h i j x y : I} {d : K} {a : Axis I} {m n : ℕ}


theorem apply_alt (a : Axis I) (b : Alt A) (h : I) (r : I → K)
    (v : s.Nodup) (u : t.Nodup) :
    Alt (apply a A h r s t).val := by
  constructor
  · intro i
    rw [apply_val _ _ _ _ v u,b.diag,zero_add,sub_self]
  intro i j
  rw [apply_val _ _ _ _ v u,apply_val _ _ _ _ v u,b.skew]
  ring

def Covers (s : List I) (r : I → K) := ∀ i, r i ≠ 0 → i ∈ s

def Admits (c : I → I → Prop) (h : I) (r : I → K) (t : List I) :=
  ∀ i j, c i j → r i ≠ 0 → c h j ∧ j ∈ t

def Matches (c : I → I → Prop) (A B : Matrix I I K) := ∀ i j, c i j → A i j = B i j

variable {c : I → I → Prop}

theorem piece (p : Covers s r) (q : Admits c h r t) (d : Matches c A B)
    (i j : I) (y : c i j) :
    (if i ∈ s ∧ j ∈ t then r i*A h j else 0) = r i*B h j := by
  by_cases z : r i = 0
  · simp [z]
  obtain ⟨w,m⟩ := q i j y z
  rw [if_pos ⟨p i z,m⟩,d _ _ w]

variable [Fintype I]

theorem cell_formula (b : Alt A) (h : I) (r : I → K) (i j : I) :
    ((fork h r)ᵀ * A * fork h r) i j = A i j + r i*A h j - r j*A h i := by
  rw [right_fork,fork_column,fork_column,b.diag,b.skew i h]
  ring

theorem exactOn (a : Axis I) (v : s.Nodup) (u : t.Nodup) (b : Alt B)
    (w : Symmetric c) (p : Covers s r) (q : Admits c h r t) (d : Matches c A B) :
    Matches c (apply a A h r s t).val ((fork h r)ᵀ * B * fork h r) := by
  intro i j e
  rw [apply_val _ _ _ _ v u,cell_formula b,d i j e,piece p q d i j e,piece p q d j i (w e)]

theorem exactAll (a : Axis I) (b : Alt A) (h : I) (v : s.Nodup) (p : Covers s r) :
    (apply a A h r s a.indices).val = (fork h r)ᵀ * A * fork h r :=
  Matrix.ext fun i j => exactOn (c:=fun _ _ => True) a v a.nodup b (fun _ _ _ => trivial)
    p (fun _ j _ _ => ⟨trivial,a.contains j⟩) (fun _ _ _ => rfl) i j trivial

end
end FastLDMI.Tier.Rectangular
