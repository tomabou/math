import GMP.Graphic.Correction

/-!
# From local corrections to the full residual

The shell can be embedded in a larger index type. The induced matrix
and the ordinary external prices are checked on entries. The only
possible exception is the bud. This file transfers the local F4
calculation to the hypothesis used to cancel both linear and mixed
terms of the inverse.
-/

namespace GMP.Graphic.Shell

open Matrix Finset

variable {A I : Type} [Fintype I] [DecidableEq I]

/-- Embed one maximal shell in the common uneliminated exchange. -/
structure Placement (H : Shell A) (N : Mat I I) (lev : I → ℤ)
    (guard : I → Prop) (B : Mat A I) (D : ℤ) where
  pos : H.I ↪ I
  bud : I
  budHigh : D-H.t ≤ lev bud
  budFree : ¬guard bud
  table : H.M = N.submatrix pos pos
  same : ∀ i, lev (pos i) = H.level i
  protect : ∀ i, guard (pos i) ↔ H.prot i
  rep_eq : ∀ a i, B a (pos i) = H.rep a i
  price : ∀ i j, j ∉ Set.range pos → j ≠ bud → N (pos i) j ≠ 0 →
    ¬guard (pos i) ∧ ¬guard j ∧ D ≤ lev (pos i) + lev j

namespace Placement

variable {H K : Shell A} {N : Mat I I} {lev : I → ℤ} {guard : I → Prop}
    {B : Mat A I} {D f : ℤ} {h h' : Vec A} {v : Vec I}
    (p : H.Placement N lev guard B D)

def region := univ.image p.pos

omit [Fintype I] in
theorem mem (i : H.I) : p.pos i ∈ p.region := mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem restrict_sum (v : Vec I) (z : ∀ j, j ∉ p.region → v j = 0) (x : Vec I) :
    x ⬝ᵥ v = (x ∘ p.pos) ⬝ᵥ (v ∘ p.pos) := by
  change (∑ j, x j * v j) = ∑ i, x (p.pos i) * v (p.pos i)
  rw [← sum_subset (subset_univ p.region) (fun j _ hj => mul_eq_zero_of_right _ (z j hj))]
  exact sum_image (f := fun j => x j * v j) p.pos.injective.injOn

theorem restrict_rhs (z : ∀ j, j ∉ p.region → v j = 0) (i : H.I) :
    (H.M *ᵥ (v ∘ p.pos)) i = (N *ᵥ v) (p.pos i) := by
  rw [p.table]
  exact (p.restrict_sum v z (N (p.pos i))).symm

theorem restrict_valid (z : ∀ j, j ∉ p.region → v j = 0)
    (rhs : ∀ i ∈ p.region, lev i < f ∨ guard i → (N *ᵥ v) i = 0) :
    H.Valid f (v ∘ p.pos) := by
  constructor
  · intro i hi
    rw [p.restrict_rhs z i] at hi
    exact le_of_not_gt fun lt => hi (rhs _ (p.mem i) (.inl (by rwa [p.same])))
  · intro i hp
    rw [p.restrict_rhs z i]
    exact rhs _ (p.mem i) (.inr ((p.protect i).mpr hp))

/-- The two original-coordinate vectors use positions of this shell.
Those coordinates do not occur in external representations apart
from the bud. -/
def Local (h : Vec A) : Prop :=
  ∀ a, h a ≠ 0 → ∀ j, j ∉ p.region → j ≠ p.bud → B a j = 0

variable [Fintype A]
theorem difference (hf : H.t < f) (a : p.Local h) (b : p.Local h')
    (agree : ∀ u, H.Valid f u → h ⬝ᵥ H.out u = h' ⬝ᵥ H.out u) :
    LocalChange N lev guard p.region f (D-f) ((h-h') ᵥ* B) := by
  have bh : D - f < lev p.bud := lt_of_lt_of_le (by omega) p.budHigh
  refine ⟨?_,?_,?_⟩
  · intro j hj ne
    by_cases e : j = p.bud
    · rw [e]; exact ⟨bh, p.budFree⟩
    exfalso
    apply ne
    apply Finset.sum_eq_zero
    intro i _
    by_cases y : h i = 0
    · by_cases x : h' i = 0
      · simp [y,x]
      · exact mul_eq_zero_of_right _ (b _ x _ hj e)
    · exact mul_eq_zero_of_right _ (a _ y _ hj e)
  · intro i hi test j hj nz
    by_cases e : j = p.bud
    · rw [e]; exact ⟨bh, p.budFree⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    have out : j ∉ Set.range p.pos := by
      rintro ⟨t,rfl⟩
      exact hj (p.mem t)
    obtain ⟨ng,free,le⟩ := p.price k j out e nz
    have := test.resolve_right ng
    exact ⟨by omega,free⟩
  · intro v z rhs
    have hv := p.restrict_valid z rhs
    have eq : ((h-h') ᵥ* B) ∘ p.pos = (h-h') ᵥ* H.rep := by
      funext i
      simp [vecMul,dotProduct,p.rep_eq]
    rw [p.restrict_sum v z,eq,← dotProduct_mulVec,sub_dotProduct]
    exact sub_eq_zero.mpr (agree _ hv)

variable [DecidableEq A]
theorem calculated {e : A} {q : Candidate A} (hf : H.t < f)
    (derive : Calculation e f h H q) (one : H.beta e = 1)
    (a : p.Local h) (b : p.Local (H.short e h q)) :
    LocalChange N lev guard p.region f (D-f) ((h-H.short e h q) ᵥ* B) :=
  p.difference hf a b fun _ ok => derive.dot one hf ok

end Placement
end GMP.Graphic.Shell
