import NR15.Last.Strip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open RangeCheck

theorem strip_full (h : Stack.Lists z Q) (a : (strip A s z u).1.1 < u) :
    forces A (support s) Q (strip A s z u).1 := by
  have le : (positions A s z).1 ≤ (strip A s z u).1.1 := by
    change min (positions A s z).1 u < u at a
    change _ ≤ min (positions A s z).1 u
    omega
  intro k j c b v i hi
  choose idx hb e using fun q => h.exists (b q)
  have r : Elim.Relation (s.1+1) (board A s z) idx c := by
    apply enough (Nat.le_add_right _ (s.1+1)) hb
    intro p hp
    change p < (positions A s z).1 at hp
    have w := v p (hp.trans_le le)
    rw [(strip_hit (hp.trans_le le)).1] at w
    change ∑ q, board A s z ((positions A s z).2 p) (idx q) * c q = 0
    simpa only [board,rectangle_in _ (on_board hp).1 (hb _),e] using w
  obtain ⟨p,x,rfl⟩ := mem_image.mp hi
  have f := mem_range.mp x
  simpa only [board,rectangle_in _ f (hb _),e] using r p (by omega)

theorem strip_valid (A : Grid F) (s : Stack) (h : Stack.Lists z Q) (u : ℕ) :
    Valid A (support s) Q u (strip A s z u) := by
  refine ⟨min_le_right _ _,?_,?_,fun _ => strip_minor,fun a => strip_full h a⟩
  · intro i hi
    rw [(strip_hit hi).1]
    exact mem_image_of_mem _ (mem_range.mpr (on_board (hi.trans_le strip_le)).1)
  · intro i hi
    rw [(strip_hit hi).2]
    exact h.get (on_board (hi.trans_le strip_le)).2

/-- Spanning may be composed across consecutive row strips. The
saturated case works because the old witness is a minor of the strip. -/
theorem Valid.extend {b : Answer} {U : Finset ℕ}
    (old : Valid A P Q u y) (step : Valid A S Q u b)
    (v : ∀ i < y.1.1, y.1.2 i ∈ S)
    (m : S ⊆ U) (p : U ⊆ P ∪ S) :
    Valid A U Q u b := by
  refine ⟨step.count,fun _ e => m (step.rows _ e),step.cols,step.good,?_⟩
  intro a k j c l g i hi
  have f := step.test a j c l g
  rcases mem_union.mp (p hi) with e|e
  · have w := old.bound (step.test a) v
    exact old.test (w.trans_lt a) j c l (fun r hr => f _ (v r hr)) i e
  · exact f i e


end NR15.Last
