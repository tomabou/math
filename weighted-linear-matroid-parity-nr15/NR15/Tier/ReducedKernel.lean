import NR15.Tier.Condense
import NR15.Tier.Width

/-!
For any nonzero query, the number of surviving static coordinates
is at most one plus the number of variable coordinates. In particular
the divide-and-conquer process shrinks even for very singular blocks.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew Matrix Finset
variable {I F : Type} [Field F] [Fintype I] [DecidableEq I]
  {A : Matrix I I F} {c p s u : Finset I} {x y : I → F}

theorem Pivots.kernel (h : Pivots A c p) (q : c ⊆ s) :
    OnKernel (padded A s) (padded (residual A p) (s \ p : Finset I))
      (remove F p) (lift A p).mulVecLin := by
  have sub := h.sub.trans q
  have left (x : I → F) (v : padded A s x) : lift A p *ᵥ remove F p x = x := by
    apply h.unique
    · intro i n
      simp [remove,n]
    · exact fun i g => v.2 i (sub g)
  constructor
  · intro x v
    constructor
    · intro i n
      by_cases g : i ∈ p
      · simp [remove,g]
      · have a : i ∉ s := fun e => n (mem_sdiff.mpr ⟨e,g⟩)
        simp [remove,g,v.1 _ a]
    · intro i m
      rw [residual,← mulVec_mulVec,left _ v]
      exact v.2 _ (mem_sdiff.mp m).1
  · intro y v
    constructor
    · intro i n
      exact ((h.extend y).1 i (fun a => n (sub a))).trans
        (v.1 _ (fun e => n (mem_sdiff.mp e).1))
    · intro i hi
      change (A *ᵥ lift A p *ᵥ y) i = 0
      rw [mulVec_mulVec]
      by_cases g : i ∈ p
      · exact (h.extend y).2 i g
      · exact v.2 i (mem_sdiff.mpr ⟨hi,g⟩)
  · exact left
  · intro y v
    ext i
    by_cases t : i ∈ p
    · have n : i ∉ s \ p := by simp [t]
      simp [remove,t,v.1 _ n]
    · simpa [remove,t] using (h.extend y).1 i t

def Query (A : Matrix I I F) (s : Finset I) := ∃ x, Line F (padded A s) x

theorem Pivots.query (h : Pivots A c p) (q : c ⊆ s) (w : Query A s) :
    Query (residual A p) (s \ p) := by
  obtain ⟨x,l⟩ := w
  exact ⟨_,(h.kernel q).line l⟩

theorem Pivots.width (h : Pivots A c p) (q : c ⊆ s) (w : Query A s) :
    (c \ p).card ≤ (s \ c).card + 1 := by
  obtain ⟨v,g⟩ := h.query q w
  obtain ⟨k,n⟩ := Function.ne_iff.mp g.ne
  let B := residual A p
  let E := c \ p
  let T := s \ c
  let b : ↥E → I := Subtype.val
  let M : Matrix (↥T) (↥E) F := B.submatrix Subtype.val b
  let z : I → F := Pi.single k (1:F)
  have inject (y : ↥E → F) (d : M *ᵥ y = 0) (zero : (z ∘ b) ⬝ᵥ y = 0) : y = 0 := by
    let x := gather F b y
    have sp : ∀ i, i ∉ E → x i = 0 := by
      intro i e
      apply gather_miss
      rintro ⟨j,rfl⟩
      exact e j.property
    have ker : padded B (s \ p : Finset I) x := by
      constructor
      · exact fun j a => sp _ (fun e => a (sdiff_subset_sdiff q Subset.rfl e))
      · intro i hi
        by_cases a : i ∈ c
        · exact h.static_zero (fun j r => sp _ (fun t => r (mem_sdiff.mp t).1)) i a
        · let j : ↥T := ⟨i,mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,a⟩⟩
          exact (dot_gather b (B i) y).trans (congrFun d j)
    obtain ⟨t,e⟩ := g.gen x ker
    rw [← dot_gather] at zero
    change z ⬝ᵥ x = 0 at zero
    rw [e,dotProduct_smul,smul_eq_mul] at zero
    have ne : z ⬝ᵥ v ≠ 0 := by simpa [z] using n
    rw [(mul_eq_zero.mp zero).resolve_right ne,zero_smul] at e
    ext j
    exact (gather_tag (tag := b) Subtype.val_injective y j).symm.trans (congrFun e _)
  simpa only [Fintype.card_coe] using card_of_inj_one M _ inject

theorem Pivots.width_union (h : Pivots A c p) (q : c ⊆ s) (w : Query A s)
    (b : s ⊆ u) : (u \ p).card ≤ 2*(u \ c).card + 1 := by
  have n := h.width q w
  have m : (s \ c).card ≤ (u \ c).card := card_le_card (sdiff_subset_sdiff b Subset.rfl)
  have k : u \ p ⊆ (u \ c) ∪ (c \ p) := by
    intro i hi
    simp only [mem_sdiff,mem_union] at *
    tauto
  have v := (card_le_card k).trans (card_union_le _ _)
  omega

end NR15.Tier.Stream
