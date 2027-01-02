import NR15.Tier.EvenSplit

/-! Transfer ordinary matrix kernels along row and column permutations. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Matrix Sum Set NR53.Skew

variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I]

theorem padded_univ (A : Matrix I I F) : padded A univ = nullspace A := by
  funext x
  apply propext
  simp [padded, nullspace, funext_iff]

theorem reindex (A : Matrix I I F) {e : J → I} (h : Function.Bijective e) :
    OnKernel (nullspace (A.submatrix e e)) (nullspace A) (gather F e) (lookup F e) := by
  have a := principal_kernel A h.1
  rw [h.2.range_eq, padded_univ] at a
  exact a

theorem Response.reindex {A : Matrix I I F} {e : J → I} {z : J → F}
    (h : Response F (nullspace (A.submatrix e e)) z) (p : Function.Bijective e) :
    Response F (nullspace A) (gather F e z) := (Tier.reindex A p).transport h

namespace Builder
open Ordinary NR53
variable {x : Input F} (T : Selection (even x).pairs)

abbrev Original := Rows (B x) ⊕ Sel (oldSet T) False (Legs T)
abbrev Renamed := Option (Fin (even x).rows ⊕ (↥T × Bool))

def rename : Original T → Renamed T
  | inl (inl i) => some (inl (rowAxis x i))
  | inl (inr _) => none
  | inr y => some (inr (column T y))

theorem rename_bij : Function.Bijective (rename T) := by
  constructor
  · rintro ((i|u)|a) ((j|v)|b) h <;>
      simp [rename, (column_bij T).1.eq_iff, (rowAxis_bij x).1.eq_iff] at h ⊢ <;>
      assumption
  · rintro (_|(i|k))
    · exact ⟨inl (inr ()),rfl⟩
    · obtain ⟨r,rfl⟩ := (rowAxis_bij x).2 i
      exact ⟨inl (inl r),rfl⟩
    · obtain ⟨z,rfl⟩ := (column_bij T).2 k
      exact ⟨inr z,rfl⟩

variable {A : Matrix (Rows (B x)) (Sel (oldSet T) False (Legs T)) F}

theorem rename_matrix (matchA : ∀ i j,
      A (inl i) j = selected (even x).matrix T (rowAxis x i) (column T j))
    (empty : ∀ j, A (extra (B x)) j = 0) :
    bipartite A =
      (border (bipartite (selected (even x).matrix T)) 0).submatrix (rename T) (rename T) := by
  ext i j
  rcases i with ((a|⟨⟩)|k) <;> rcases j with ((b|⟨⟩)|l) <;>
    simp [bipartite, fromBlocks, border, rename, matchA, show ∀ j, A (inr ()) j = 0 from empty]

variable [Fintype (Sel (oldSet T) False (Legs T))]

theorem extra_read (matchA : ∀ i j,
      A (inl i) j = selected (even x).matrix T (rowAxis x i) (column T j))
    (empty : ∀ j, A (extra (B x)) j = 0)
    (free : Free (even x).matrix T) (size : 2*T.card = (even x).rows)
    {v : Original T → F} (h : Response F (nullspace (bipartite A)) v) :
    v (inl (extra (B x))) ≠ 0 := by
  rw [rename_matrix T matchA empty] at h
  have p := (h.reindex (rename_bij T)).head (bipartite_alt _)
  have k := p.mpr (regular_of_free free size)
  have a := gather_tag (rename_bij T).1 v (inl (extra (B x)))
  rw [← a]
  exact k

end Builder
end NR15.Tier
