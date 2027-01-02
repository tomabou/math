import NR15.Tier.WireOwner

/-! The ordinary contact formula in terms of the two short blocks
of outer contacts and the rectangular solve on all ordinary axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset

variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ}
variable (Z : FieldBook F I E V) (d : Fin h ≃ E) (Q : Matrix (Fin h) I F)

def canon (i : I) (x : V) : F :=
  match Z.names.symm x with
  | .inl j => axis F i j
  | .inr (e,b) => if b then 0 else Q (d.symm e) i

@[simp] theorem canon_first (i j : I) : canon Z d Q i (Z.names.first j) = axis F i j := by
  simp [canon,Names.first]
@[simp] theorem canon_tip (i : I) (e : E) : canon Z d Q i (Z.names.extra e true) = 0 := by
  simp [canon,Names.extra]
@[simp] theorem canon_outer (i : I) (e : Fin h) : canon Z d Q i (outer Z d e) = Q e i := by
  simp [canon,outer,Names.extra]

theorem solution (q : ∀ i, system Z d *ᵥ Q.col i = (right Z d).col i) :
    Solution Z (canon Z d Q) := by
  have a (i : I) : canon Z d Q i ∘ Z.names.first = axis F i :=
    funext (canon_first Z d Q i)
  refine ⟨a,fun i => ?_⟩
  rw [clean_iff Z d (canon_tip Z d Q i),a,
    show canon Z d Q i ∘ outer Z d = Q.col i from funext (canon_outer Z d Q i),q]
  exact funext fun j => (dot_axis ((right Z d) j) i).symm

def contact := Z.mat.submatrix (outer Z d) Z.names.first
def core := Z.mat.submatrix (outer Z d) (outer Z d)

theorem read_canon (x : V → F) (i : I) :
    x ⬝ᵥ canon Z d Q i = x (Z.names.first i) + (x ∘ outer Z d) ⬝ᵥ Q.col i := by
  rw [dotProduct,split_sum Z d]
  simp only [canon_first,canon_outer,tip,canon_tip,mul_zero,sum_const_zero,add_zero]
  exact congrArg (· + ((x ∘ outer Z d) ⬝ᵥ Q.col i)) (dot_axis (x ∘ Z.names.first) i)

theorem kernel_row (a : Alt Z.mat) (i j : I) :
    kernel Z (canon Z d Q) i j =
      Z.mat (Z.names.first i) (Z.names.first j) - ((contact Z d)ᵀ * Q) i j +
      (Qᵀ * (contact Z d + core Z d * Q)) i j := by
  have p : Z.mat (Z.names.first i) ∘ outer Z d = -((contact Z d)ᵀ i) :=
    funext fun e => a.entry _ _
  have e : (Z.mat *ᵥ canon Z d Q j) ∘ outer Z d = (contact Z d + core Z d * Q).col j :=
    funext fun k => read_canon Z d Q (Z.mat (outer Z d k)) j
  change canon Z d Q i ⬝ᵥ Z.mat *ᵥ canon Z d Q j = _
  rw [dotProduct_comm,read_canon,e]
  change Z.mat (Z.names.first i) ⬝ᵥ canon Z d Q j + _ = _
  rw [read_canon,p,neg_dotProduct,← sub_eq_add_neg,dotProduct_comm _ (Q.col i)]
  rfl

end NR15.Tier.Wire
