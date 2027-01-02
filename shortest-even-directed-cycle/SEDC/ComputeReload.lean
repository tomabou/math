import SEDC.ComputeHeight
import WeightedEdmonds.Algorithm.Resolver

/-!
# Reconstructing a weighted-slice evaluator from a sparse snapshot

The local interpolation procedure only requires height estimates for the
translated coefficients along a probe. The binary coefficient bound supplies
them for every choice of center, ray and truncation length.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Compute

open UCost WSlope WSlope.Global WSlope.LocalEval
open WScaling WScaling.Polynomial WScaling.Interface

variable {S : Spec} {X ι : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {n P : X → ℕ} {a d : ℕ}
    {g : (x : X) → Poly (n x) (S.k (χ x))}
    {c y : (x : X) → Fin (n x) → S.k (χ x)}
    {p : (x : X) → Weight (n x)} {μ : X → ℤ}
    [Fintype ι] {sys : (x : X) → System a d ι (S.k (χ x))}

theorem uniformHeight
    (h : Local.Device E sys (fun x => coefficients d (c x)
      (current (g x) (p x) (μ x) (P x))))
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d) (hbin : ∀ x, Binary (g x))
    (hc : UCost.RCost.Center E c) (hy : UCost.RCost.Center E y) :
    ∃ b, Bits E b ∧ Local.SafeHeight S (χ := χ) sys
      (fun x => coefficients d (c x) (current (g x) (p x) (μ x) (P x)))
      (fun x => y x - c x) b := by
  obtain ⟨C,hC,hc'⟩ := Local.center_bound h.labels.small hc
  obtain ⟨Y,hY,hy'⟩ := Local.center_bound h.labels.small hy
  have hg := h.sampleCount.small.bits.add (.const 2)
  have hv := (hg.add ((hY.add hC).add (.const 1))).max (.const 2)
  have hz := (hv.add hC).add (.const 1)
  refine ⟨_,lane_bits h.labels.small.bits d hz,?_⟩
  intro x l r _ i α
  rw [stage, moved_coefficients _ _ _ (current_degree (hd x) _ _ _)]
  refine lane_bound (hd x) (hbin x) ?_ (p x) (μ x) i.val (box (Fin (n x)) d α)
  intro j
  refine (hgt_add (S.H (χ x)) _ _).trans (Nat.add_le_add_right ?_ 1)
  refine Nat.add_le_add ?_ (hc' x j)
  unfold cut
  split
  · apply le_max_of_le_left
    exact (hgt_mul (S.H (χ x)) _ _).trans (Nat.add_le_add
      ((hgt_grid (S.H (χ x)) (S.k (χ x)) l.val).trans (Nat.add_le_add_right l.isLt.le 2))
      ((hgt_sub (S.H (χ x)) _ _).trans
        (Nat.add_le_add_right (Nat.add_le_add (hy' x j) (hc' x j)) 1)))
  · exact le_max_of_le_right (hgt_zero (S.H (χ x)) (S.k (χ x)))

variable [DecidableEq ι] [∀ i, DecidableEq (S.k i)]

/-- Evaluate the sparse table at a new center using the certified
local translation procedure. -/
theorem current_table
    (h : Local.Device E sys (fun x => coefficients d (c x)
      (current (g x) (p x) (μ x) (P x))))
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d) (hbin : ∀ x, Binary (g x))
    (hc : UCost.RCost.Center E c) (hy : UCost.RCost.Center E y) :
    Sparse.Data E (fun x => snapshot a d (y x) (current (g x) (p x) (μ x) (P x))) := by
  obtain ⟨b,hb,hh⟩ := uniformHeight h hd hbin hc hy
  have hv : UCost.RCost.Center E (fun x => y x - c x) :=
    fun e j hj => (hy e j hj).sub (hc e j hj)
  intro Y σ D e i hi α hα
  apply (h.output hv hb hh e i hi α hα).congr
  intro u
  dsimp only
  rw [moved_coefficients _ _ _ (current_degree (hd _) _ _ _), sub_add_cancel]
  rfl

theorem current_value
    (h : Local.Device E sys (fun x => coefficients d (c x)
      (current (g x) (p x) (μ x) (P x))))
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d) (hbin : ∀ x, Binary (g x))
    (hc : UCost.RCost.Center E c) (hy : UCost.RCost.Center E y)
    {i : (x : X) → Fin (P x)} (hi : N E (fun x => (i x).val)) :
    UCost.F E (fun x => MvPolynomial.eval (y x)
      (current (g x) (p x) (μ x) (P x) (i x))) :=
  (current_table h hd hbin hc hy (From.refl E) i hi
    (fun x => zeroIndex a d (Fin (n x))) (fun _ _ _ => N.const 0)).congr
    fun _ => snapshot_zero a d _ _ _

theorem oracle
    (h : Local.Device E sys (fun x => coefficients d (c x)
      (current (g x) (p x) (μ x) (P x))))
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d) (hbin : ∀ x, Binary (g x))
    (hc : UCost.RCost.Center E c) :
    UFast.Oracle E (fun x => current (g x) (p x) (μ x) (P x)) := by
  intro Y σ D e v hv i hi
  exact current_value (g := fun y => g (σ y)) (c := fun y => c (σ y))
    (p := fun y => p (σ y)) (μ := fun y => μ (σ y))
    (y := v) (i := i) (h.comp e) (fun y => hd (σ y))
    (fun y => hbin (σ y)) (hc.comp e) hv hi

end SEDC.Compute

end

noncomputable section
set_option autoImplicit false

namespace SEDC.Compute

open UCost WScaling WScaling.Polynomial WScaling.Interface
open WScaling.Change WScaling.Change.Schedule Fast Cost.Integral
open scoped Classical

variable {S : Spec} [Work S] {X : Type} {χ : X → S.I} {E : Env S χ}
    {n : X → ℕ} {a d ℓ floor : ℕ} {f : Cost.Integral.Family a d ℓ}
    {g : (x : X) → Poly (n x) (S.k (χ x))}
    {p : (x : X) → Weight (n x)} {s : (x : X) → State (n x) (S.k (χ x))}
    {z : (x : X) → Fin (n x) → S.k (χ x)}

/-- Restore a charged evaluator from the live numerical state. -/
theorem reload (hn : N E n)
    (hd : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d) (hbin : ∀ x, Binary (g x))
    (hf : UFast.Stable S f) (hp : ∀ x, 0 < (s x).prec.toNat)
    (hs : ∀ x, (s x).prec ≤ 2 * WScaling.budget (n x) d)
    (h : UFast.Loaded E a d g p s z)
    (hr : ∀ x, Firm (S.H (χ x)) (specialize (S.k (χ x)) f) (g x) (p x) (s x)
      (reserveSize a d floor (n x)) (z x)) :
    UCost.RCost.Center E z ∧ UFast.Bundle E g p s := by
  obtain ⟨hmu,hp',hz,ht⟩ := packed_input (θ := z) (p := p) (s := s)
    (a := a) hn hd hbin (UFast.size_bound hf floor hn)
    (fun x => (hr x).2) hs h
  have dev := UCost.Local.standard
    (A := fun x => stateAt (g x) (p x) (s x) (s x).prec.toNat d (z x))
    hf hn hp' ht
    (fun x _ => (hr x).1.endpoint (hp x) (horizon_end _ (_root_.RCost.cap_le (hs x))))
  refine ⟨hz,hmu,hp',?_⟩
  exact fun t => oracle (g := g) (c := z) (p := p) (μ := fun x => (s x).mu)
    (P := fun x => (s x).prec.toNat) dev hd hbin hz t

end SEDC.Compute

end
