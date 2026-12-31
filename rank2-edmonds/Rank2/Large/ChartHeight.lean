import Rank2.Large.Frame
import Rank2.GridCode

/-! The denominator and numerator bounds of a delayed projection can be
reset to the size of one inverse of bounded original columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module

variable {E K : Type} [Field K] [Fintype E] [DecidableEq E]
  {P : Matrix E E K} {J : Finset E} {V : Submodule K (E → K)}
  {b N : ℕ} {g : Gauge K}

def Generated (g : Gauge K) (b : ℕ) (V : Submodule K (E → K)) : Prop :=
  ∃ S : Set (E → K), span K S = V ∧ ∀ x ∈ S, ∀ i, height g (x i) ≤ b

omit [Fintype E] [DecidableEq E] in
theorem Generated.zero (g : Gauge K) (b : ℕ) (E : Type) :
    Generated g b (⊥ : Submodule K (E → K)) :=
  ⟨∅,Submodule.span_empty,by simp⟩

omit [Fintype E] [DecidableEq E] in
theorem Generated.add (h : Generated g b V) {x : E → K}
    (hx : ∀ i, height g (x i) ≤ b) : Generated g b (V ⊔ K ∙ x) := by
  obtain ⟨S,rfl,hs⟩ := h
  refine ⟨S ∪ {x},span_union _ _,?_⟩
  rintro y (hy|hy)
  · exact hs y hy
  · rw [Set.mem_singleton_iff] at hy; exact hy ▸ hx

theorem select_basis {L : Type} (v : L → E → K) (ht : span K (Set.range v) = ⊤) :
    ∃ f : E → L, IsUnit (Matrix.of fun i j => v (f j) i) := by
  obtain ⟨T,h,_,he,hi⟩ := exists_linearIndependent' K v
  let _ : Finite T := hi.finite_of_isNoetherian
  let _ : Fintype T := Fintype.ofFinite T
  let B := Basis.mk hi (he.trans ht).ge
  have hc : Fintype.card E = Fintype.card T := by
    simpa using finrank_eq_card_basis B
  let e : E ≃ T := Fintype.equivOfCardEq hc
  let A := Matrix.of fun i j => v (h (e j)) i
  refine ⟨h ∘ e,Matrix.mulVec_surjective_iff_isUnit.mp ?_⟩
  have ha : Set.range A.col = Set.range (v ∘ h) := by
    ext y
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨e j,rfl⟩
    · rintro ⟨i,rfl⟩; obtain ⟨j,rfl⟩ := e.surjective i; exact ⟨j,rfl⟩
  have hr : A.mulVecLin.range = ⊤ := by
    rw [range_mulVecLin,ha,he,ht]
  exact LinearMap.range_eq_top.mp hr

theorem Chart.bounded_basis (h : Chart P J V) (hv : Generated g b V) :
    ∃ B : Matrix E J K, (∀ j, B.col j ∈ V) ∧ IsUnit (axes K J*B) ∧ Small g b B := by
  obtain ⟨S,rfl,hs⟩ := hv
  let v : S → J → K := fun x => axes K J *ᵥ x.val
  have ht : span K (Set.range v) = ⊤ := by
    have he : Set.range v = (axes K J).mulVecLin '' S := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩; exact ⟨x,x.2,rfl⟩
      · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
    rw [he,← LinearMap.map_span]
    exact h.surj
  obtain ⟨f,hf⟩ := select_basis v ht
  let B : Matrix E J K := Matrix.of fun i j => (f j).val i
  refine ⟨B,fun j => subset_span (f j).2,?_,fun i j => hs _ (f j).2 i⟩
  exact hf

def chartBound (N b : ℕ) :=
  2 + multH N (multH N b (invH N b)) 2 + 3

theorem small_identity (g : Gauge K) (E : Type) [DecidableEq E] :
    Small g 2 (1 : Matrix E E K) := by
  intro i j
  rw [one_apply]; split
  · exact height_one _
  · exact height_zero _

theorem Chart.small (h : Chart P J V) (hv : Generated g b V) (he : Fintype.card E ≤ N) :
    Small g (chartBound N b) P := by
  have hj : Fintype.card J ≤ N :=
    (Fintype.card_coe J).le.trans ((Finset.card_le_univ _).trans he)
  obtain ⟨B,hB,hU,hb⟩ := h.bounded_basis hv
  have ha : Small g b (axes K J * B) := by
    rw [axes_mul]; exact hb.submatrix _ _
  have hu := ha.inverse hj (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hU))
  have hs := small_identity g E
  have hc : Small g 2 (axes K J) := hs.submatrix _ _
  rw [h.formula hB hU]
  exact hs.sub ((hb.mul hu he hj hj).mul hc he hj he)

end Rank2.Large
