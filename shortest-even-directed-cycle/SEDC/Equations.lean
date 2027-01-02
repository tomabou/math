import SEDC.ChartCount
import WeightedEdmonds.Tables.Equations

/-!
# A fixed family of homogeneous multiaffine equations

We use the sparse dependence and primitive integer lift from Weighted
Edmonds. Here the model has two adjugate entries and two marked factors.
Its independent scalar parameter gives the homogeneity argument. Its
compatibility with ring maps transports the resulting equations from the
rationals to the integers and then to every field.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Chart

open MvPolynomial
open WSlope (Test)
open WSlope.Global (Local SparseFamily)
open WSlope.Param (Index Vanishes Graded LowDegree sparse_relations
  graded_family selected_degree radial_component)
open Cost.Integral (Family Lift primitive specialize over)
open Weighted.Capacity (orbit)

variable {s ℓ : ℕ} {k : Type} [Field k]

/-- Scale just the independent scalar by a fresh indeterminate. -/
private def radial (s : ℕ) (k : Type) [Field k] :
    Param s → Polynomial (MvPolynomial (Param s) k)
  | none => Polynomial.C (X none) * Polynomial.X
  | some a => Polynomial.C (X (some a))

private theorem radial_model (i : Local s 4) :
    eval₂Hom (Polynomial.C.comp C) (radial s k) (boxModel s k i) =
      Polynomial.C (boxModel s k i) * Polynomial.X := by
  rw [boxModel_at, boxModel, model, ← MvPolynomial.coeff_map, map_decode,
    decode, decode, coeff_C_mul, coeff_C_mul]
  change Polynomial.C (X none) * Polynomial.X * _ = Polynomial.C (X none) * _ * Polynomial.X
  exact mul_right_comm _ _ _

private theorem vanishes_component (f : Test (Local s 4) k)
    (h : eval₂Hom C (boxModel s k) f = 0) (n : ℕ) :
    eval₂Hom C (boxModel s k) (homogeneousComponent n f) = 0 := by
  let φ : k →+* Polynomial (MvPolynomial (Param s) k) := Polynomial.C.comp C
  let ρ := eval₂Hom φ (radial s k)
  have he : ρ.comp C = φ := RingHom.ext fun _ => eval₂Hom_C _ _ _
  have hs (i : Local s 4) : ρ (boxModel s k i) = Polynomial.C (boxModel s k i) * Polynomial.X :=
    radial_model i
  have hz := congrArg ρ h
  rw [map_zero, map_eval₂Hom, he] at hz
  simp only [hs] at hz
  rw [← radial_component]
  exact (congrArg (fun p => Polynomial.coeff p n) hz).trans (Polynomial.coeff_zero n)

/-- The choice of homogeneous components preserves sparsity, including
the requirement that every equation be nonzero. -/
private theorem graded_relations {f : Index ℓ (Local s 4) → Test (Local s 4) k}
    (hf : SparseFamily f ℓ) (hv : Vanishes (boxModel s k) f) :
    ∃ g : Index ℓ (Local s 4) → Test (Local s 4) k,
      SparseFamily g ℓ ∧ Vanishes (boxModel s k) g ∧ LowDegree g ℓ ∧ Graded g := by
  obtain ⟨n, hs, _⟩ := graded_family f hf
  choose j hj hz using hs.sparse
  refine ⟨fun t => homogeneousComponent (n (j t)) (f (j t)),
    ⟨fun t => hs.nonzero (j t), fun t => ⟨t, hj t, hz t⟩⟩, ?_, ?_, ?_⟩
  · exact fun t => vanishes_component _ (hv (j t)) _
  · exact fun t => selected_degree _ t (hj t) (hz t)
  · exact fun _ => ⟨_, homogeneousComponent_isHomogeneous _ _⟩

private theorem over_model (k : Type) [Field k] (i : Local s 4) :
    over k (boxModel s ℤ i) = boxModel s k i :=
  model_map (Int.castRingHom k) _

private theorem over_subst (k : Type) [Field k] (g : Test (Local s 4) ℤ) :
    over k (eval₂Hom C (boxModel s ℤ) g) = eval₂Hom C (boxModel s k) (over k g) := by
  unfold over
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.eval₂Hom_map_hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · ext z
    simp
  · exact funext (over_model k)

private theorem model_transfer {f : Test (Local s 4) ℚ} {g : Test (Local s 4) ℤ}
    (hf : eval₂Hom C (boxModel s ℚ) f = 0) (h : Lift f g) (k : Type) [Field k] :
    eval₂Hom C (boxModel s k) (over k g) = 0 := by
  obtain ⟨a, _, ha⟩ := h.line
  have hz : eval₂Hom C (boxModel s ℤ) g = 0 := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_zero]
    change over ℚ _ = 0
    rw [over_subst, ha, map_mul, hf, mul_zero]
  rw [← over_subst, hz, over, map_zero]

private theorem integral_family {f : Index ℓ (Local s 4) → Test (Local s 4) ℚ}
    (hs : SparseFamily f ℓ) (hv : Vanishes (boxModel s ℚ) f)
    (hℓ : LowDegree f ℓ) (hg : Graded f) :
    ∃ g : Family s 4 ℓ, g.p = 2 ∧ ∀ (k : Type) [Field k],
      SparseFamily (specialize k g) ℓ ∧ Vanishes (boxModel s k) (specialize k g) ∧
      LowDegree (specialize k g) ℓ ∧ Graded (specialize k g) := by
  choose p hp using fun i => primitive (hs.nonzero i)
  refine ⟨⟨2, p⟩, rfl, ?_⟩
  intro k _
  refine ⟨⟨fun i => (hp i).nonzero k, ?_⟩, fun i => model_transfer (hv i) (hp i) k,
    fun i _ hm => hℓ i _ ((hp i).support k hm), ?_⟩
  · intro t
    obtain ⟨a, ha, hz⟩ := hs.sparse t
    exact ⟨a, fun j => ((hp a).degree k j).trans (ha j),
      fun j hj => Nat.eq_zero_of_le_zero (((hp a).degree k j).trans (hz j hj).le)⟩
  · intro i
    obtain ⟨n, hn⟩ := hg i
    exact ⟨n, (hp i).graded k hn⟩

theorem at_arity (s : ℕ) :
    ∃ g : Family s 4 (orbit 4 s + 1), g.p = 2 ∧ ∀ (k : Type) [Field k],
      SparseFamily (specialize k g) (orbit 4 s + 1) ∧
      Vanishes (boxModel s k) (specialize k g) ∧
      LowDegree (specialize k g) (orbit 4 s + 1) ∧ Graded (specialize k g) := by
  obtain ⟨f, hs, hv⟩ := sparse_relations (boxModel s ℚ) boxModel_degree (count s)
  obtain ⟨g, hg, hz, hl, hd⟩ := graded_relations hs hv
  exact integral_family hg hz hl hd

/-- One family, independent of the graph, its order and the field. The
characteristic tag used by the cost model is two. -/
theorem universal :
    ∃ (s ℓ : ℕ) (g : Family s 4 ℓ), 0 < s ∧ ℓ ≤ 2^s ∧ g.p = 2 ∧
      ∀ (k : Type) [Field k], SparseFamily (specialize k g) ℓ ∧
        Vanishes (boxModel s k) (specialize k g) ∧
        LowDegree (specialize k g) ℓ ∧ Graded (specialize k g) := by
  obtain ⟨g, hp, hg⟩ := at_arity 128
  exact ⟨128, orbit 4 128 + 1, g, by decide, arity_fit, hp, hg⟩

end SEDC.Chart

end
