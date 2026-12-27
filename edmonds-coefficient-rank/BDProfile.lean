import BDDivide
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Local observations and stabilization on homogeneous arrays

A profile gives two sets of positions at each tensor degree and size.
For the application these are the full and the proper-support pivots.
The tests deciding both sets need only be finite at a fixed degree and size.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank
open Filter
variable {d n k m h : ℕ} {F : Type} [Field F]

structure Profile (d : ℕ) where
  full : (h n : ℕ) → {K : Type} → [Field K] → Data d n K → OI.Slots d h n → Prop
  part : (h n : ℕ) → {K : Type} → [Field K] → Data d n K → OI.Slots d h n → Prop
  tests : (h n : ℕ) → Finset (Poly d n)
  agree (h n : ℕ) {K : Type} [Field K] [Infinite K] (A B : Data d n K) :
    (∀ p ∈ tests h n, onData A p ≠ 0 ↔ onData B p ≠ 0) →
      (∀ p, full h n A p ↔ full h n B p) ∧ (∀ p, part h n A p ↔ part h n B p)
  extend (h : ℕ) {k n : ℕ} (lt : k < n) {K : Type} [Field K] [Infinite K]
    (A : Data d n K) (f : Inc k n) (p : OI.Slots d h k) :
      full h k (pull A f) p → part h n A (fun i => OI.move f (p i))

abbrev Budget (d : ℕ) := ℕ × Finset (Test d)
def Flat (s : Budget d) (A : Data d n F) : Prop :=
  ∀ t ∈ s.2, t.Uniform A

/-- All nonzero observations persist. Zero observations of degree at
most h persist. -/
def Stable (s : Budget d) (h : ℕ) (A B : Data d n F) : Prop :=
  ∀ t ∈ s.2, ∀ f : Inc t.arity n,
    (t.Lit A f → t.Lit B f) ∧ (t.poly.totalDegree ≤ h → t.Lit B f → t.Lit A f)

def Done (U : Profile d) (h : ℕ) (A : Data d n F) : Prop :=
  ∀ p, U.full h n A p → U.part h n A p

def Adequate (U : Profile d) (s : Budget d) (h : ℕ) (A : Data d n F) : Prop :=
  ∀ B : Data d n F, Stable s h A B → Done U h B

lemma eventually_test (t : Test d) : ∀ᶠ s : Budget d in atTop, t ∈ s.2 := by
  classical
  filter_upwards [eventually_ge_atTop (α := Budget d) (0,{t})] with s hs
  exact hs.2 (Finset.mem_singleton_self _)

lemma eventually_size (m : ℕ) : ∀ᶠ s : Budget d in atTop, m ≤ s.1 := by
  filter_upwards [eventually_ge_atTop (α := Budget d) (m,∅)] with s hs
  exact hs.1

def Listed (U : Profile d) (h : ℕ) (s : Budget d) : Prop :=
  ∀ i ≤ OI.pivotBound d h, ∀ p ∈ U.tests h i, Test.mk i p ∈ s.2

lemma eventually_listed (U : Profile d) (h : ℕ) :
    ∀ᶠ s : Budget d in atTop, Listed U h s := by
  have r : ∀ᶠ s : Budget d in atTop,
      ∀ i ∈ Finset.range (OI.pivotBound d h + 1),
      ∀ p ∈ U.tests h i, Test.mk i p ∈ s.2 := by
    apply (eventually_all_finset _).mpr
    intro i _
    apply (eventually_all_finset _).mpr
    intro p _
    exact eventually_test _
  filter_upwards [r] with s hs
  exact fun i hi => hs i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

def cut (A : Data d n F) (le : k ≤ n) : Data d k F :=
  pull A (Fin.castLEOrderEmb le)

lemma homogeneous_stop [Infinite F] (U : Profile d) (h : ℕ) {s : Budget d}
    (ls : Listed U h s) {A : Data d n F} (flat : Flat s A)
    (big : OI.pivotBound d h ≤ n) :
    ∃ k, 0 < k ∧ k ≤ OI.pivotBound d h ∧
      ∃ f : Inc k n, Done U h (pull A f) := by
  classical
  let D := fun i => if hi : i ≤ n then cut A hi else (0 : Data d i F)
  have transfer : ∀ i j, 0 < i → i < j → j ≤ OI.pivotBound d h →
      ∀ (p : OI.Slots d h i), U.full h i (D i) p →
      ∀ (f : Fin i → Fin j), StrictMono f → U.part h j (D j) (fun t => OI.move f (p t)) := by
    intro i j _ ij hj p hp f hf
    let u : Inc i j := OrderEmbedding.ofStrictMono f hf
    have gj := hj.trans big
    have gi := ij.le.trans gj
    have a : ∀ q ∈ U.tests h i, onData (D i) q ≠ 0 ↔ onData (pull (D j) u) q ≠ 0 := by
      intro q hq
      dsimp only [D]
      rw [dif_pos gi,dif_pos gj]
      exact flat ⟨i,q⟩ (ls i (ij.le.trans hj) q hq)
        (Fin.castLEOrderEmb gi) (u.trans (Fin.castLEOrderEmb gj))
    exact U.extend h ij (D j) u p (((U.agree _ _ _ _ a).1 p).mp hp)
  obtain ⟨k,hk,le,stop⟩ := OI.pivot_stabilizes
    (fun i => U.full h i (D i)) (fun i => U.part h i (D i)) transfer
  have kn := le.trans big
  refine ⟨k,hk,le,Fin.castLEOrderEmb kn,?_⟩
  unfold Done
  dsimp only [D] at stop
  rw [dif_pos kn] at stop
  exact stop

end BoundedRank
