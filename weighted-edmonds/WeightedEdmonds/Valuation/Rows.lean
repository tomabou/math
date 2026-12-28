import WeightedEdmonds.Cube.FunctionFields
import WeightedEdmonds.Scaling.Updates

/-!
# From the concrete last sample to every polynomial at full precision

This theorem combines the falling-threshold argument and the concrete
carrier problem with the nested score test. The sample carrier hypotheses
and a common optimal full-chart minor on the last interval are explicit.
-/

noncomputable section
namespace WeightedCube.Carrier
open MvPolynomial Module Weighted.Gauss Weighted.Falling

variable {Ω L Γ k₀ : Type} [Field L] [Field k₀] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrder Ω] [Fintype Ω] {u : Valuation L Γ} (r : Data u k₀)
    (X : Problem Ω L Γᵒᵈ) {d s : ℕ} {C₀ k : ℕ → ℕ}
    (hk : Monotone k) (W : Weighted.Falling.Rows.Data d s Ω C₀)
    (B : ℕ) (h : X.Ready (Weighted.Falling.Rows.sample hk W) B)
    (large : (Weighted.Falling.Rows.model d s k C₀ hk).cutoff ≤ B)
    (grow : ∀ j, k j + k j < k (j+1))
    (A : Finset Ω) {J : Type} [Fintype J] [DecidableEq J]
    (b : Basis J L (restrictTotalDegree (Rows A X.n ⊕ A) L (X.degree A.card)))

include r h large grow in
theorem finest (hu : X.ν = Valued.ord u) (hn : 1 ≤ X.n)
    (hpos : 0 < W.P) (ha : A.card ≤ k 0)
    (hb : Weighted.Chart.testDegree (Fintype.card (Rows A X.n ⊕ A)) X.n ≤ X.degree A.card)
    {a t : L} (hn₁ : a ≠ 0) (hs : X.scale W.P ≠ 0) (hn₂ : t ≠ 0)
    (hm : u (X.scale W.P) ^ 2 = u a * u t)
    {e : J → Ω ⊕ (Rows A X.n ⊕ A) →₀ ℕ}
    (h₁ : Wins u b (testTuple X A Finset.univ) a e)
    (h₂ : Wins u b (testTuple X A Finset.univ) t e)
    (z : L) (hz : u t ≤ u z) (f : MvPolynomial (Rows A X.n ⊕ A) L) :
    norm u (aeval (noisy (testTuple X A (X.reference A)) z) f) =
      norm u (aeval (noisy (testTuple X A Finset.univ) z) f) := by
  let Y := testTuple X A Finset.univ
  let δ := limit u (X.reference A)
  have hnest : sub δ ∘ Y = testTuple X A (X.reference A) :=
    nested_of_subset u X A _ _ (Finset.subset_univ _)
  have hdeg (j : Ω) (i : Rows A X.n ⊕ A) : degreeOf j (sub δ (Y i)) ≤ X.n := by
    rw [show sub δ (Y i) = _ from congrFun hnest i]
    exact sample_degree A (X.reference A) X.n X.b X.p hn X.hp j i
  have hr : 1 ≤ Fintype.card (Rows A X.n ⊕ A) := by
    haveI : Nonempty (Rows A X.n ⊕ A) := ⟨.inl (fun _ => 0)⟩
    exact Fintype.card_pos
  have he := sample_score u X hu A W.P b hk W B h large grow hpos le_rfl ha hs
  rw [← hnest] at he ⊢
  have ht := (endpoint b Y δ hn₁ hs hn₂ hm h₁ h₂ he).2
  exact (r.precision_criterion Y b δ hn₂ hr hn hb hdeg).mp ht z hz f

include r h large grow in
/-- On a fixed integer-exponent mesh we need only an input coefficient
condition over the original subfield. The common winning minor and
endpoint comparison are supplied by the proof. -/
theorem integer_finest (hu : X.ν = Valued.ord u) (hn : 1 ≤ X.n)
    (hpos : 0 < W.P) (ha : A.card ≤ k 0)
    (hb : Weighted.Chart.testDegree (Fintype.card (Rows A X.n ⊕ A)) X.n ≤ X.degree A.card)
    {F : Subfield L} {H : ℕ} {ρ : Γ} {q : ℤ}
    (hc : ∀ i, Over F (b i).val)
    (hy : ∀ i, Over F (testTuple X A Finset.univ i))
    (hH : (∑ j, (b j).val.totalDegree) ≤ H)
    (hf : Mesh.Discrete u F H.factorial ρ) (hp : 0 < ρ) (hl : ρ < 1)
    {a t : L} (h₁ : u a = ρ ^ (2*q))
    (hm : u (X.scale W.P) = ρ ^ (2*q+1)) (h₂ : u t = ρ ^ (2*q+2))
    (z : L) (hz : u t ≤ u z) (f : MvPolynomial (Rows A X.n ⊕ A) L) :
    norm u (aeval (noisy (testTuple X A (X.reference A)) z) f) =
      norm u (aeval (noisy (testTuple X A Finset.univ) z) f) := by
  have hn₁ : a ≠ 0 := u.pos_iff.mp (by rw [h₁]; exact zpow_pos hp _)
  have hs : X.scale W.P ≠ 0 := u.pos_iff.mp (by rw [hm]; exact zpow_pos hp _)
  have hn₂ : t ≠ 0 := u.pos_iff.mp (by rw [h₂]; exact zpow_pos hp _)
  obtain ⟨e,_,he⟩ := attain_minor u b (testTuple X A Finset.univ) hs
  have hw : Wins u b (testTuple X A Finset.univ) (X.scale W.P) e := he
  have ha' := hw.moves hs hn₁ hc hy hH (Mesh.factorial_safe hf hp hl hm h₁ le_rfl (by omega))
  have ht' := hw.moves hs hn₂ hc hy hH (Mesh.factorial_safe hf hp hl hm h₂ (by omega) le_rfl)
  exact finest r X hk W B h large grow A b hu hn hpos ha hb hn₁ hs hn₂
    (Mesh.middle hp h₁ hm h₂) ha' ht' z hz f

end WeightedCube.Carrier

end

/-!
# The compressed model specializes to the actual coefficient readout

All free variables can stay independent during the Schur reduction.
Only a permutation and a zero extension of the exponent vector are
needed to identify the row on the carrier with the row of the model.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial WSlope WSlope.Param WSlope.Global WScaling.Polynomial
open WeightedCube.Table WeightedCube.Carrier
open scoped Classical

variable {K F : Type} [Field K] [Field F] {N t d m : ℕ}
    (T R : Finset (Fin m))

def embed : Block T.card (Fin m) :=
  ⟨Subtype.val ∘ T.equivFin.symm, Subtype.val_injective.comp T.equivFin.symm.injective⟩

def reorder (i : Rows T d) : Local T.card d := i ∘ T.equivFin.symm

theorem reordered (i : Rows T d) :
    exponent T d i = Finsupp.mapDomain (embed T) (box (Fin T.card) d (reorder T i)) := by
  change Finsupp.mapDomain (Subtype.val : T → Fin m) (box T d i) =
    Finsupp.mapDomain (Subtype.val ∘ T.equivFin.symm) _
  rw [Finsupp.mapDomain_comp]
  apply congrArg (Finsupp.mapDomain (Subtype.val : T → Fin m))
  ext j
  rw [Finsupp.mapDomain_equiv_apply,box_apply,box_apply]
  simp [reorder]

theorem local_all (b : Fin m → F) :
    localize (active Finset.univ) b = WeightedCube.shift b := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [localize]
  · intro i
    simp [localize,WeightedCube.shift,point,active,fill,add_comm]

theorem coeff_data (b : Fin m → F) (p : Poly m F) (i : Rows T d) :
    data T d b p (.inl i) =
      coeff (box (Fin T.card) d (reorder T i)) (atBlock (embed T) b p) := by
  change coeff (exponent T d i) (localize (active T) b p) = _
  rw [same_row T Finset.univ d (Finset.subset_univ T),local_all,reordered,atBlock, RingHom.comp_apply,
    restrict_coeff]

open WeightedCube.Vars

def chartMap (d : ℕ) : MvPolynomial (Fin m) K →+* RF (Fin m ⊕ Rows T d) K :=
  (incl _).comp (rename Sum.inl).toRingHom

theorem rows_at (b : Fin m → K) (p : Poly m K) (i : Rows T d) :
    incl _ (rename Sum.inl (samples T R d b p (.inl i))) =
      coeff (box (Fin T.card) d (reorder T i))
        (atBlock (embed T) (chartMap T d ∘ point (active R) b)
          (MvPolynomial.map (WeightedCube.Vars.const (Fin m ⊕ Rows T d)) p)) := by
  have hm : (chartMap T d (K := K)).comp C = WeightedCube.Vars.const _ :=
    RingHom.ext fun a ↦ congrArg (incl _) (rename_C _ _)
  have he := congrFun (map_samples T R d (chartMap T d) b p) (.inl i)
  rw [hm,coeff_data] at he
  exact he

end Weighted.Capacity

end

/-!
# The §25 hypotheses for every scaled determinant

The individual ranks alone suffice. The scalar factor, the center,
the free variables and the integer weights are arbitrary.
-/

noncomputable section
set_option autoImplicit false

namespace Weighted.Capacity

open MvPolynomial WSlope WSlope.Param WSlope.Global WScaling.Polynomial
open WeightedCube.Table WeightedCube.Carrier
open scoped Classical

variable {K F : Type} [Field K] [Field F] {N t d m : ℕ}
    (T R : Finset (Fin m))

open WeightedCube.Vars

theorem represented [Infinite K] (M : Square N K) (A : Fin m → Square N K) (c : K)
    (ha : ∀ i, (A i).rank ≤ d) (b : Fin m → K) :
    Nonempty (Presentation
      (fun i : Rows T d ↦ samples T R d b (C c * (pencil M A).det) (.inl i))
      (response d T.card) (orbit d T.card)) := by
  let φ := WeightedCube.Vars.const (Fin m ⊕ Rows T d) (K := K)
  let θ := chartMap T d ∘ point (active R) b
  let E := fun i ↦ (A i).map φ
  have hr : ∀ i, ((E ∘ embed T) i).rank ≤ d :=
    fun i ↦ (WScaling.Layers.map_rank_le _ _).trans (ha _)
  obtain ⟨g,z,hg,hz⟩ := present φ (affine (M.map φ) E θ) (E ∘ embed T) (φ c) hr
  refine ⟨{ Ξ := Coord T.card d, g := g ∘ reorder T, a := z,
            degree := fun i ↦ hg _, count := count d T.card, value := ?_ }⟩
  intro i
  rw [rows_at,map_mul,map_C,WScaling.Layers.map_pencil,atBlock_det]
  exact hz _

open WScaling.Change

theorem rank_scale (a : K) (M : Square N K) : (a • M).rank ≤ M.rank := by
  have he : a • M = (a • (1 : Square N K)) * M := by rw [Matrix.smul_mul,Matrix.one_mul]
  rw [he]
  exact Matrix.rank_mul_le_right _ _

theorem reweighted (t : K) (w : WScaling.Weight m) (M : Square N K) (A : Fin m → Square N K) :
    reweight t w (pencil M A).det =
      (pencil M (fun i ↦ (t ^ w i) • A i)).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change reweight t w (pencil M A i j) = _
  simp only [pencil,Matrix.of_apply,WScaling.Polynomial.entry, reweight,
    map_add,eval₂Hom_C,map_sum,map_mul,eval₂Hom_X',Matrix.smul_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem scaled [Infinite K] (φ : F →+* K) (t : K) (w : WScaling.Weight m) (μ : ℤ)
    (M : Square N F) (A : Fin m → Square N F) (ha : ∀ i, (A i).rank ≤ d) (b : Fin m → K) :
    Nonempty (Presentation (fun i : Rows T d ↦ samples T R d b
      (profile t w μ (MvPolynomial.map φ (pencil M A).det)) (.inl i))
      (response d T.card) (orbit d T.card)) := by
  rw [WScaling.Layers.map_pencil,profile,reweighted]
  exact represented T R _ _ _ (fun i ↦ (rank_scale _ _).trans
    ((WScaling.Layers.map_rank_le _ _).trans (ha _))) _

end Weighted.Capacity

end
