import FastLDMI.Arbor.Fusion

/-!
# A two-axis leaf in an arbitrary physical basis
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {L M A B : Matrix V V K} {q : V → ℤ} {h : V} {D : Finset V}

theorem basis_coord (u : IsUnit L.det) (d : D = ∅ ∨ D = univ) :
    Same (graph D 0) (basis L * graph D 0) := by
  apply Same.eq_of_on ((basis_iso u).map (coord_plane _)) (coord_plane _)
  rintro _ ⟨x,rfl⟩
  rw [← mulVec_mulVec,basis_mv,coord_on]
  have z := coord_on.mp (show On (graph D (0 : Matrix V V K)) _ from ⟨x,rfl⟩)
  rcases d with rfl|rfl
  · have e : pos (graph ∅ (0 : Matrix V V K) *ᵥ x) = 0 :=
      funext fun i => z.1 i (notMem_empty _)
    rw [e,mulVec_zero]
    exact ⟨fun _ _ => rfl,fun i b => (notMem_empty i b).elim⟩
  have e : mom (graph univ (0 : Matrix V V K) *ᵥ x) = 0 :=
    funext fun i => z.2 i (mem_univ _)
  rw [e,mulVec_zero]
  exact ⟨fun i b => (b (mem_univ _)).elim,fun _ _ => rfl⟩

namespace Table

def pair (q : V → ℤ) (L A : Matrix V V K) : Table V K :=
  {leaf q A with map := slide A * basis L}

theorem pair_state (u : IsUnit L.det) (d : D = ∅ ∨ D = univ) (A : Matrix V V K) (q : V → ℤ) :
    Same ((leaf q A).state D) ((pair q L A).state D) := by
  change Same (slide A * graph D 0) (slide A * basis L * graph D 0)
  rw [Matrix.mul_assoc]
  exact (basis_coord u d).map _

theorem pair_offers (u : IsUnit L.det) (A : Matrix V V K) (q : V → ℤ) :
    (pair q L A).offers = (leaf q A).offers := by
  ext P
  constructor
  · rintro ⟨J,j,e⟩
    exact ⟨J,j,Layer.change e (pair_state u j A q).symm (Same.refl _)⟩
  rintro ⟨J,j,e⟩
  exact ⟨J,j,Layer.change e (pair_state u j A q) (Same.refl _)⟩

theorem pair_good (u : IsUnit L.det) (a : Alt A) (b : Respects (-q) q A)
    (size : Fintype.card V = 2) (h : V) : (pair q L A).Good h := by
  have p := leaf_good a b size h
  refine ⟨⟨⟨(slide_iso a).mul (basis_iso u),?_⟩,?_⟩,?_⟩
  · intro D v J e
    exact p.bound D v J (((pair_state u v A q).test J).mpr e)
  · intro J j
    exact (pair_state u j A q).even (p.even j)
  rw [pair_offers u]; exact p.full

theorem pair_map (u : IsUnit L.det) (A : Matrix V V K) (q : V → ℤ) :
    (pair q L ((L⁻¹)ᵀ * (-A) * L⁻¹)).map = screen L A := (basis_slide u _).symm

/-- The array stored at a leaf is indexed in its current two axes. -/
def inBasis (L B : Matrix V V K) := (L⁻¹)ᵀ * B * L⁻¹

theorem inBasis_alt (a : Alt B) (L : Matrix V V K) : Alt (inBasis L B) := by
  apply Star.alt_of_quad
  intro v
  rw [inBasis,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

theorem inBasis_price (p : Compatible q q M) (b : Respects (-q) q B) :
    Respects (-q) q (inBasis M B) := (p.inv.filt.transpose.mul b).mul p.inv.filt

theorem pair_action (p : IsUnit M.det) (q : V → ℤ) (L B : Matrix V V K) :
    (pair q L B).act (basis M) = pair q (M * L) (inBasis M B) := by
  have a : basis M * (slide B * basis L) = slide (inBasis M B) * basis (M*L) := by
    rw [← Matrix.mul_assoc,basis_slide p,Matrix.mul_assoc,basis_mul]; rfl
  simp only [Table.act,pair,leaf,a]

theorem pair_price (b : Respects (-q) q B) (a : Alt B) (p : Fintype.card V = 2)
    (h : V) (l : ℤ) : Respects (-grow q h l) (grow q h l) B := by
  intro i j n
  have d := a.ne n
  have e : h ∈ ({i,j} : Finset V) := by
    rw [show ({i,j} : Finset V) = univ from
      eq_of_subset_of_card_le (subset_univ _) (by simp [p,d])]
    simp
  simp only [mem_insert,mem_singleton] at e
  have y := b n
  rw [Pi.neg_apply] at y
  rw [Pi.neg_apply,grow,grow]
  split_ifs <;> first | omega | grind

end Table
end
end FastLDMI.Polar
