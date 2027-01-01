import FastLDMI.Tier.Rewrite.Tally

/-! # A positive branch after all its children have been reconstructed -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

variable {v₀ : V → K} {H : Polar.Change V K}

structure Base (P Q : Book V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) (l : ℤ) (f : V → K) (p : V → ℤ)
    (x : Bed V K) (A : Polar.Change V K) : Prop extends Stem P C h q M l f p where
  sheet : Sheet Q C x A
  split : ∃ i, C i ∧ x.m i ≠ x.m h
  mate : ∀ i, C i → P.mate i = Q.mate i
  pay : ∀ i, C i → P.pay i = Q.pay i
  fair : Fair C P p Q x.q

structure Next (C : V → Prop) (h b : V) (p w : V → ℤ) (l : ℤ) (v₀ : V → K)
    (H : Polar.Change V K) (u : Store V K) (N A : Polar.Change V K) : Prop where
  center : C b
  parity : ∀ i, C i → u.q b % 2 = u.q i % 2
  ready : v₀ b = 1 ∧ ∀ i, C i → v₀ i ≠ 0 → u.q b ≤ u.q i
  prices : Shift C b u.q w l
  map : ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V},
    Span C a → ∀ k, a k = b →
      block a N = fuse k (v₀ ∘ a) (u.B.submatrix a a) * block a A
  path : ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V},
    Span C a → ∀ k j, a k = b → a j = h →
      Along (u.q ∘ a) k (p ∘ a) j l (block a H)

namespace Base
variable {R : Polar.Change V K} (g : Base P Q C h q M l f p x A)
include g
omit [Fintype V]

theorem closed (i : V) (c : C i) : C (P.mate i) := by
  rw [g.mate i c]; exact g.sheet.mate c

theorem stem (s : Fits S C P) (z : Arrayed S C Q x Y u R o)
    (d : Next C h b p w l v₀ H u N R)
    (y : ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V}, Span C a →
      block a N = block a H * block a M * turn K (pull a S.pick)) :
    Stem (S.updated o) C b w N l v₀ u.q := by
  have r : Regular S C P := ⟨s,g.closed,g.ordinary,z.together⟩
  have t : Balanced S C P o p u.q := Balanced.fair z.balance g.fair
  refine ⟨g.positive,d.center,?_,d.parity,d.ready,d.prices,?_,?_⟩
  · intro i c
    change S.book.mate i ≠ i
    rw [s.mate i c]
    exact g.ordinary i c
  · intro U _ _ a c
    obtain ⟨j,u⟩ := c.fill _ g.center
    obtain ⟨k,v⟩ := c.fill _ d.center
    exact (r.relation c t (y c)).ordinary (d.path c k j v u) g.positive (g.base c)
  intro U _ _ a c k v
  obtain ⟨j,u⟩ := c.fill _ g.center
  have t₀ := (r.relation c t (y c)).good (d.path c k j v u) g.positive (g.base c) (g.good c u)
  rwa [Book.rise _ _ _ _ _ _ (d.prices.view c v)] at t₀

theorem lift (s : Fits S C P) (z : Arrayed S C Q x Y u R o)
    (d : Next C h b p w l v₀ H u N R) (t : Retained C x u R)
    (y : ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V}, Span C a →
      block a N = block a H * block a M * turn K (pull a S.pick)) :
    Back S C P q Y b w N (.fork l v₀ u.toBed u.nodes) := by
  have r : Tier.Branch (S.updated o) C b w N l v₀ u.toBed R :=
    ⟨g.stem s z d y,z.cache.toSheet,t.distinct g.center d.center g.split,d.map⟩
  exact ⟨o,z.together,Balanced.grow (Balanced.fair z.balance g.fair)
    g.prices d.prices g.center d.center,.fork r z.cache.stored⟩

end Base

end
end FastLDMI.Tier.Rewrite
