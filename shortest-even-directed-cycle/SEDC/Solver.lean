import SEDC.Search
import SEDC.ComputeReload

/-!
# From a certified evaluator to the minimum weight

This file uses the existing command interpreter for binary scaling.
The proof obligation on a running state is the same for a cut and a
digit. The two operations share the restoration and selection theorem
below. A copied even layer is handled by the existing doubling program.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Solver

open WScaling hiding Row
open UCost WScaling.Interface WScaling.Change WScaling.Change.Schedule WScaling.Polynomial
open Cost.Integral UFast Fast Weighted.Capacity
open scoped Classical

variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n : X → ℕ}
    {a d ℓ : ℕ} {f : Cost.Integral.Family a d ℓ}
    {g : (x : X) → Poly (n x) (S.k (χ x))}
    {p : (x : X) → Weight (n x)}
    {s : (x : X) → State (n x) (S.k (χ x))}
    {z : (x : X) → Row (n x) (S.k (χ x))}

/-- The algebraic obligations are separate from the costed evaluator.
They are invariant under restriction of the family of instances. -/
structure Data (E : Env S χ) (f : Cost.Integral.Family a d ℓ)
    (g : (x : X) → Poly (n x) (S.k (χ x))) : Prop where
  arity : 0 < a
  width : ∀ x, a < n x
  positive : 1 ≤ d
  labels : N E n
  degree : ∀ x i, MvPolynomial.degreeOf i (g x) ≤ d
  binary : ∀ x, Compute.Binary (g x)
  present : ∀ x, Search.Presents d (g x)
  small : ∀ i, WSlope.Param.LowDegree (specialize (S.k i) f) ℓ
  laws : Stable S f
  existence : ∀ x, Existence (specialize (S.k (χ x)) f) (g x)

theorem Data.comp (h : Data E f g) (e : From E σ D) : Data D f (fun y => g (σ y)) :=
  ⟨h.arity,fun y => h.width (σ y),h.positive,h.labels.comp e,
    fun y => h.degree (σ y),fun y => h.binary (σ y),fun y => h.present (σ y),
    h.small,h.laws,fun y => h.existence (σ y)⟩

theorem Data.horizon (h : Data E f g) : N E (fun x => reserveSize a d ℓ (n x)) :=
  horizon_cost (height a d ℓ) d h.labels

variable [Work S]

theorem Data.lookup (h : Data E f g)
    (load : Loaded E a d g p s z)
    (ok : ∀ x, Firm (S.H (χ x)) (specialize (S.k (χ x)) f) (g x) (p x) (s x)
      (reserveSize a d ℓ (n x)) (z x))
    (hv : ∀ x, Valid (terms (g x)) (p x) (s x))
    (hp : ∀ x, (d:ℤ) < (s x).prec)
    (hs : ∀ x, (s x).prec ≤ 2*WScaling.budget (n x) d) :
    Bundle E g p s ∧ Emits E (fun x => TestPoint a d (g x) (p x) (s x)) := by
  obtain ⟨hz,hb⟩ := Compute.reload h.labels h.degree h.binary h.laws
    (fun x => by have := hp x; omega) hs load ok
  exact ⟨hb,Search.select h.positive h.arity h.small h.laws h.labels h.present
    (p := p) (s := s) (z := z) hv h.degree hb hp (fun x => _root_.RCost.cap_le (hs x)) hz
    (fun x => (ok x).1)⟩

/-- The state used by the interpreter, with no change of weight sign
and no optimization oracle hidden in the input. -/
def problem {k K : Type} [Field k] [Field K] {m : ℕ} (H : K → ℕ) [Cost.Work H k]
    (f : Cost.Integral.Family a d ℓ) (g : Poly m k) (w : Weight m) (b : ℕ)
    (hw : _root_.RCost.narrow b w) (hd : ∀ i, MvPolynomial.degreeOf i g ≤ d) (hne : g ≠ 0) :
    _root_.RCost.Problem d k where
  n := m
  h := b
  F := g
  target := w
  small := hw
  bounded := terms_bounded hd
  nonempty := mt (terms_nil _).mp hne
  good := (Fast.policy H (specialize k f) ℓ g).good
  promote := (Fast.policy H (specialize k f) ℓ g).promote

/-- Execute one deterministic program for the whole family of targets. -/
theorem Data.minimize (h : Data E f g) (hne : ∀ x, g x ≠ 0)
    (boot : Made E f g (fun _ _ => 0)
      (fun x => initial (WScaling.budget (n x) d) (terms (g x)))
      (fun x => reserveSize a d ℓ (n x)))
    (w : (x : X) → Weight (n x)) {b : X → ℕ} (hb : N E b)
    (hw : ∀ x, _root_.RCost.narrow (b x) (w x)) (read : UCost.RCost.Access E w) :
    ∃ μ : X → ℤ, I E μ ∧ ∀ x, IsMin (terms (g x)) (w x) (μ x) := by
  let q := fun x => problem (S.H (χ x)) f (g x) (w x) (b x) (hw x) (h.degree x) (hne x)
  have run : UCost.RCost.Protocol E a (fun i => enc (S.H i)) q := by
    refine ⟨h.labels,hb,read,boot,?_,?_,?_⟩
    · intro Y σ D e r p s z i ε _ _ hi he hp hv hg hl
      have t := h.comp e
      obtain ⟨hh,ht⟩ := t.lookup (p := p) (s := s) (z := z) hp hg hv
        (fun y => (hl y).2.2.1) (fun y => (hl y).2.2.2.2)
      exact make_digit hh t.labels t.horizon t.degree hv t.positive t.laws t.existence ht
        i ε hi he hl
    · intro Y σ D e r p s z _ _ hp hv hg hl
      have t := h.comp e
      let j := fun y => (⟨a,t.width y⟩ : Fin (n (σ y)))
      obtain ⟨hh,ht⟩ := t.lookup (p := p) (s := s) (z := z) hp hg hv
        (fun y => (margin_seed (j y) d).trans_le (hl y).1) (fun y => (hl y).2)
      exact make_cut hh t.labels t.horizon t.degree hv t.positive t.laws t.existence ht j hl
    · exact Compute.width (q := q) h.labels.small hb.small (size_bound h.laws ℓ h.labels)
        (fun _ _ _ _ _ hg => hg.2) h.binary
  exact run.execute (UCost.RCost.copies S a d)

end SEDC.Solver

end
