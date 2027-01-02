import SEDC.Frame
import WeightedEdmonds.Local.Shifts

/-!
# Exact lifts for the common-center theorem

We first obtain the fixed relations at all centers, even if the
specialized matrix is singular. The normalized integral lift supplied by
binary scaling then gives the exact tail required by the local solver.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Chart

open WSlope WSlope.Global WSlope.Param MvPolynomial
open WScaling WScaling.Polynomial WScaling.Interface
open scoped Classical

variable {n s ℓ : ℕ} {k L : Type} [Field k] [Field L]
    {f : Index ℓ (Local s 4) → Test (Local s 4) k}

theorem eq_at (φ : k →+* L) (e : Block s (Labels n)) (p : Poly (n*n+n*n) L)
    (θ : Labels n → L) (hf : Vanishes (boxModel s k) f)
    (hp : ∃ z : Param s → L, atBlock e θ p = decode z) (i : Index ℓ (Local s 4)) :
    eval₂Hom φ (blockCoeffs 4 e p θ) (f i) = 0 := by
  obtain ⟨z,hz⟩ := hp
  have hb : blockCoeffs 4 e p θ = eval₂Hom φ z ∘ boxModel s k := by
    funext j
    rw [blockCoeffs, ← atBlock_coeff, hz, Function.comp_apply, boxModel_at]
  rw [hb]
  exact hf.specialize φ z i

/-- Away from the zero set of the entire weighted polynomial the
matrix is invertible. Multiply the desired identity by that polynomial
and use polynomial extensionality to extend it to the zero set. -/
theorem eq_everywhere [Infinite L] [CharP L 2] (φ : k →+* L)
    (e : Block s (Labels n)) (c : L) (w θ : Labels n → L)
    (hf : Vanishes (boxModel s k) f) (i : Index ℓ (Local s 4)) :
    eval₂Hom φ (blockCoeffs 4 e (scaled c w) θ) (f i) = 0 := by
  by_cases hz : scaled c w = 0
  · apply eq_at φ e _ θ hf _ i
    exact ⟨0, by simp [hz, decode]⟩
  let g := formalTest φ e (scaled c w) (f i)
  have h : scaled c w * g = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, map_zero]
    by_cases hv : eval v (scaled c w) = 0
    · rw [hv, zero_mul]
    · apply mul_eq_zero.mpr
      right
      rw [show g = formalTest _ _ _ _ from rfl, formalTest_value]
      exact eq_at φ e _ v hf (represent_at e c w v hv) i
  have hg := (mul_eq_zero.mp h).resolve_left hz
  rw [← formalTest_value]
  exact (congrArg (eval θ) hg).trans (map_zero _)

variable [CharP k 2] {u : Weight (n*n+n*n)} {v : State (n*n+n*n) k}

theorem lifted_eq (φ : Polynomial k →+* L) (hφ : Function.Injective φ)
    [Infinite L] (hv : Valid (terms (F n k)) u v)
    (hf : Vanishes (boxModel s k) f) (e : Block s (Labels n))
    (θ : Labels n → k) (i : Index ℓ (Local s 4)) :
    eval₂Hom Polynomial.C (blockCoeffs 4 e (lifted (F n k) u v.mu) (Polynomial.C ∘ θ))
      (f i) = 0 := by
  letI : CharP L 2 := charP_of_injective_ringHom (φ.comp Polynomial.C).injective 2
  apply hφ
  rw [map_zero, MvPolynomial.map_eval₂Hom]
  change eval₂Hom (φ.comp Polynomial.C)
    (φ ∘ blockCoeffs 4 e (lifted (F n k) u v.mu) (Polynomial.C ∘ θ)) (f i) = 0
  rw [map_blockCoeffs, lifted_map φ hφ hv, map_F]
  exact eq_everywhere (φ.comp Polynomial.C) e (WScaling.Layers.phase (timeUnit φ hφ) (-v.mu))
    (fun j => WScaling.Layers.phase (timeUnit φ hφ) (u j)) _ hf i

theorem open_centers [Infinite k] (hv : Valid (terms (F n k)) u v)
    (hd : ∀ j, degreeOf j (F n k) ≤ 4)
    (hf : Vanishes (boxModel s k) f) (hs : SparseFamily f ℓ) (hℓ : ℓ ≤ 2^s) (P : ℕ) :
    HoldsOpen (fun θ => s < Fintype.card (Labels n) →
      Certified (canonical P f) (coefficients 4 θ (current (F n k) u v.mu P))) := by
  let L := FractionRing (Polynomial k)
  let φ := algebraMap (Polynomial k) L
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  letI : Infinite L := Infinite.of_injective (φ.comp Polynomial.C) (φ.comp Polynomial.C).injective
  let G := lifted (F n k) u v.mu
  have hd' : ∀ b j, degreeOf j (layers P G b) ≤ 4 := by
    rw [show G = lifted _ _ _ from rfl, lifted_layers hv]
    exact current_degree hd _ _ _
  rw [← lifted_layers hv]
  apply canonical_centers _ hd' f hs hℓ
  intro e θ
  obtain ⟨D,hD⟩ := block_lift P 4 G hd' e θ
  refine ⟨D,?_⟩
  rw [hD]
  exact lifted_eq φ hφ hv hf e θ

theorem reference [Infinite k] (hne : F n k ≠ 0) (hd : ∀ j, degreeOf j (F n k) ≤ 4)
    (hf : Vanishes (boxModel s k) f) (hs : SparseFamily f ℓ)
    (hℓ : ℓ ≤ 2^s) (hsize : s < n*n+n*n) :
    ∃ c : Labels n → k, (Xmat n c + Ymat n c).det ≠ 0 ∧
      Certified (canonical 1 f) (Frame.start c) := by
  have hv := initial_valid (P := 1) (by decide) (mt (terms_nil _).mp hne)
  have ho : HoldsOpen (fun c => eval c (F n k) ≠ 0) := ⟨_, hne, fun _ h => h⟩
  obtain ⟨c,h,hc⟩ := (ho.and (open_centers hv hd hf hs hℓ 1)).exists_point
  rw [eval_F] at h
  exact ⟨c, left_ne_zero_of_mul h, hc (by simpa [Labels] using hsize)⟩

end SEDC.Chart

end
