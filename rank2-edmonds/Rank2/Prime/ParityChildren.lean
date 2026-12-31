import Rank2.Prime.ParityWitness

/-! The two recursive inputs share the same dimension and height budgets. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Cut

variable {I J T K : Type} [Field K] [DecidableEq I]
    [Fintype I] [Fintype J] [Fintype T] {H : Panel T K} {c : T → K}
    {s : I → Bool} {t : J → Bool}
    {g : Gauge K} {N b w t n C G : ℕ}

omit [Fintype I] [Fintype T] [Fintype J] [DecidableEq I] in
theorem sub_probe {B : Type} [Fintype B] [DecidableEq B] (X : Matrix B B K)
    (U : Matrix B (Pair T) K) (f : I → T) (g : J → T) :
    sub (probe X U) f g =
      (U.submatrix id (grow f))ᵀ * X⁻¹ * U.submatrix id (grow g) := by
  rw [sub,probe,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

omit [DecidableEq I] in
theorem cut_card (e : I ⊕ J ≃ T) :
    Fintype.card (Pair T) = Fintype.card (Pair I) + Fintype.card (Pair J) := by
  rw [← Fintype.card_congr (split e),Fintype.card_sum]

omit [DecidableEq I] in
theorem Seen.left (h : Seen g N b H c) (e : I ⊕ J ≃ T) :
    Seen g N b (sub H (first e) (first e)) (c ∘ first e) := by
  obtain ⟨hb,hc,B,ft,dec,X,U,hn,ha,hd,hx,hu,rfl⟩ := h
  refine ⟨hb,fun _ => hc _,B,ft,dec,X,U.submatrix id (grow (first e)),?_,ha,hd,hx,
    hu.submatrix _ _,sub_probe ..⟩
  rw [cut_card e] at hn
  omega

theorem Seen.right (h : Seen g N b H c) (e : I ⊕ J ≃ T)
    (hl : (packet (sub H (first e) (first e)) s (c ∘ first e)).det ≠ 0) :
    Seen g N b (rest e H c s) (c ∘ last e) := by
  obtain ⟨hb,hc,B,ft,dec,X,U,hn,ha,hd,hx,hu,rfl⟩ := h
  let V := U.submatrix id (grow (first e))
  let W := U.submatrix id (grow (last e))
  rw [sub_probe] at hl
  change (packet (probe X V) s (c ∘ first e)).det ≠ 0 at hl
  refine ⟨hb,fun _ => hc _,B ⊕ Pair I,inferInstance,inferInstance,
    augment X V s (c ∘ first e), W.fromRows 0,?_,augment_alt ha _ _ _,
    augment_det hd hl,augment_low hb (fun _ => hc _) hx (hu.submatrix _ _) _,
    (hu.submatrix _ _).rows (fun _ _ => (height_zero _).trans hb),?_⟩
  · rw [cut_card e] at hn
    rw [Fintype.card_sum]
    omega
  · rw [transitioned hd hl,rest,sub_probe,sub_probe,sub_probe,sub_probe]
    rfl

end Rank2.Parity

