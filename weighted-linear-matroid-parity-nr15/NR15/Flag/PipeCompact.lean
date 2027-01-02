import NR15.Flag.PipeKnown

/-! The common all-slots allowance is valid on every interval,
regardless of how an earlier interval was split. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pipe
open NR53 NR15.Run Finset Numerical Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m s t q i j k a b r : ℕ} {u : Bool}
    {A : Mem (Act F)} {U V : Mem Packet} {h d w : ℕ → ℕ}
    {Z : ℕ → Finset ℕ} {X : Track F}

variable (p : Coherent u n A U V h d w Z)
    (segment : a + X.1 ≤ n) (align : ∀ t < X.1, X.2 t = A (a+t))
    (inj : ∀ l < n, Set.InjOn (name (V l)) (range (Bundle.count (V l))))


def amount (n : ℕ) (w : ℕ → ℕ) (Z : ℕ → Finset ℕ) :=
  ∑ j ∈ range n, (#(Z j) + w j)

include segment in
theorem partial_sum : ∑ j ∈ range X.1, w (a+j) ≤ amount n w Z := by
  have e : Set.InjOn (a+·) (range X.1) :=
    fun _ _ _ _ => Nat.add_left_cancel
  have b : (range X.1).image (a+·) ⊆ range n := by
    intro i m
    obtain ⟨j,h,rfl⟩ := mem_image.mp m
    exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp h) a).trans_le segment)
  rw [← sum_image e]
  exact (sum_le_sum_of_subset b).trans (sum_le_sum fun _ _ => Nat.le_add_left _ _)

include p
theorem count_births : #(births u n V d Z) ≤ amount n w Z := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j m
  exact (card_union_le _ _).trans (Nat.add_le_add_left (p.charge _ (mem_range.mp m)).made _)

include segment align inj
theorem compact (b : amount n w Z ≤ r) : Compact X r := by
  have v := (partial_sum (w:=w) (Z:=Z) segment).trans b
  refine ⟨preserves p segment align inj,⟨_,(count_births p).trans b,?_⟩,?_,?_⟩
  · intro t m i e
    rw [align t m] at e
    exact known p (by omega) e
  · refine le_trans ?_ v
    apply sum_le_sum
    intro i m
    have y := mem_range.mp m
    rw [align i y]
    exact (p.charge _ (by omega)).changes
  have y : (∑ j ∈ range X.1, (w (a+j):ℝ)) ≤ (r:ℝ) := by exact_mod_cast v
  refine le_trans ?_ y
  apply sum_le_sum
  intro i m
  have y := mem_range.mp m
  rw [align i y]
  exact (p.charge _ (by omega)).effort

end NR15.Flag.Ordered.Pipe
