import NR15.Tier.Principal
import NR15.Tier.Select
import NR53.RankTwo

/-!
Batched kernel queries, static block. A column rank profile of a
principal alternating block is also a nonsingular principal block.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew Matrix Finset
variable {I F : Type} [Field F] [Fintype I] [DecidableEq I]

def square (A : Matrix I I F) (c : Finset I) : Matrix I I F :=
  Matrix.of (fun i j => if i ∈ c ∧ j ∈ c then A i j else 0)

structure Pivots (A : Matrix I I F) (c p : Finset I) : Prop where
  alt : Alt A
  sub : p ⊆ c
  ind : LinearIndepOn F (square A c).col p
  span : ∀ i, (square A c).col i ∈ Submodule.span F ((square A c).col '' (p : Set I))

variable {A : Matrix I I F} {c p : Finset I} {x : I → F}

theorem square_inside (support : ∀ j ∉ c, x j = 0) {i : I} (hi : i ∈ c) :
    (square A c *ᵥ x) i = (A *ᵥ x) i := by
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ c
  · simp [square,hi,hj]
  · simp [support _ hj]

theorem square_off {i : I} (hi : i ∉ c) : (square A c *ᵥ x) i = 0 := by
  apply sum_eq_zero
  intro j _
  simp [square,hi]

theorem Pivots.complete (h : Pivots A c p)
    (support : ∀ j ∉ c, x j = 0) (k : ∀ i ∈ p, (A *ᵥ x) i = 0) :
    ∀ i ∈ c, (A *ᵥ x) i = 0 := by
  let f : (I → F) →ₗ[F] F :=
    { toFun := fun y => y ⬝ᵥ x
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have val (i : I) (hi : i ∈ c) : f ((square A c).col i) = -(A *ᵥ x) i := by
    rw [← Pi.neg_apply,← neg_mulVec,h.alt.transpose.symm]
    change (square A c).col i ⬝ᵥ x = Aᵀ i ⬝ᵥ x
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ c
    · simp [square,hi,hj]
    · simp [support _ hj]
  have sub : Submodule.span F ((square A c).col '' (p : Set I)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [val i (h.sub hi),k _ hi,neg_zero]
  intro i hi
  have e := LinearMap.mem_ker.mp (sub (h.span i))
  rwa [val _ hi,neg_eq_zero] at e

theorem Pivots.vanish (h : Pivots A c p) (v : padded A p x) : x = 0 := by
  have supp : ∀ j ∉ c, x j = 0 := fun j n => v.1 _ (fun e => n (h.sub e))
  have hit := h.complete supp v.2
  have vanish : square A c *ᵥ x = 0 := by
    ext i
    by_cases t : i ∈ c
    · exact (square_inside supp t).trans (hit _ t)
    · exact square_off t
  let f := fun j : ↥p => x j.val
  have zero : ∑ j : ↥p, f j • (square A c).col j.val = 0 := by
    ext i
    change _ = (0 : I → F) i
    rw [← vanish]
    have cut : ∑ j ∈ p, square A c i j * x j = ∑ j, square A c i j * x j :=
      sum_subset (subset_univ _) (fun j _ n => by rw [v.1 _ n,mul_zero])
    rw [mulVec,dotProduct,← cut,← Finset.sum_coe_sort p (fun j => square A c i j * x j)]
    simp [f,mul_comm]
  have eq := Fintype.linearIndependent_iff.mp h.ind f zero
  ext j
  by_cases n : j ∈ p
  · exact eq ⟨j,n⟩
  · exact v.1 _ n

end NR15.Tier.Stream
