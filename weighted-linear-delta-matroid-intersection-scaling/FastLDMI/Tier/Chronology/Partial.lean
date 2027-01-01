import FastLDMI.Tier.Chronology.Extension

/-! # Partial merges of a single branch into its hub group -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Chronology
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}

structure Family (g k : V → V) (h : V) : Prop where
  fixed : k h = h
  change : Merges g k
  outside : ∀ i, k i ≠ h → k i = g i

structure Partial (g k : V → V) (h : V) (τ : V → V) : Prop where
  change : Merges g τ
  next : Merges τ k
  outside : ∀ i, k i ≠ h → τ i = g i

theorem family (o : Opens s a b P x L h l z N) : Family (descend x h l z).m x.m h :=
  ⟨o.opened.fixed,o.finer,fun _ t => (old_m t).symm⟩

theorem Family.start (d : Family g k h) : Partial g k h g :=
  ⟨fun _ _ e => e,d.change,fun _ _ => rfl⟩

theorem Family.last (d : Family g k h) : Partial g k h k :=
  ⟨d.change,fun _ _ e => e,d.outside⟩

def together (τ : V → V) (i h : V) (j : V) := if τ j = τ i then τ h else τ j

theorem joined (τ : V → V) (i h : V) : Merges τ (together τ i h) := by
  intro u v t; simp only [together,t]

theorem Partial.join (d : Partial g k h τ) (v : Family g k h) (a : k i = h) :
    Partial g k h (together τ i h) := by
  refine ⟨fun _ _ p => joined _ _ _ (d.change p),?_,?_⟩
  · intro r t p
    unfold together at p
    split at p <;> split at p
    · next c q => rw [d.next c,d.next q]
    · next c q => rw [d.next c,a,← d.next p,v.fixed]
    · next c q => rw [d.next q,a,d.next p,v.fixed]
    exact d.next p
  intro j p
  exact (if_neg (show τ j ≠ τ i from fun u => p ((d.next u).trans a))).trans (d.outside j p)

theorem Partial.finished (d : Partial g k h τ) (f : Family g k h)
    (t : ∀ i, k i = h → τ i = τ h) : Merges k τ := by
  intro i j d₀
  by_cases e : k i = h
  · exact (t _ e).trans (t _ (d₀.symm.trans e)).symm
  have p : k j ≠ h := by rwa [← d₀]
  rw [d.outside i e,d.outside j p,← f.outside i e,← f.outside j p,d₀]

theorem Partial.clean (d : Partial g k h τ) (e : Clean σ g) (u : Clean σ k)
    (r : σ h ≠ h) : Clean σ τ := by
  refine ⟨?_,fun j p i z => u.2 j p i (d.next z)⟩
  intro i p
  have x : k i ≠ h := by
    rw [u.1 i p]
    exact fun b => r (b ▸ p)
  rw [d.outside _ x,e.1 _ p]

theorem same_hub (τ : V → V) (i h : V) : together τ i h h = τ h := by
  unfold together;split <;> rfl
end
end FastLDMI.Tier.Chronology
