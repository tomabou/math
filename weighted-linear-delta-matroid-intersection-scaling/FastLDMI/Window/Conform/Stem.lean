import FastLDMI.Window.Conform.Prices

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

theorem relation {X : Matrix U U K} (P : Tier.Book V K) (e : U → V)
    (p : Polar.Compatible (q ∘ e) (r ∘ e) X)
    (v : Tier.block e M = Polar.basis X * Tier.block e L) :
    (P.tile e q M).Relation (P.tile e r L) ∅ (Polar.basis X) := by
  have zero (J : Finset U) : J ∆ ∅ = J := by ext; simp [mem_symmDiff]
  refine ⟨?_,?_,?_⟩
  · intro J; rw [zero];rfl
  · intro J _; rw [zero,Polar.Table.cap,Polar.Table.cap];exact congrArg (_-·) p.sum
  change _ = Tier.block _ _ * _
  rw [v,turn_empty,Matrix.mul_one]
  rfl

structure Retuned (C : V → Prop) (h k : V) (l : ℤ)
    (q r : V → ℤ) (M N : Polar.Change V K) : Prop where
  basis : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ i j, e i = h → e j = k → ∃ X : Matrix U U K,
      Polar.Compatible (r ∘ e) (q ∘ e) X ∧
      Polar.Compatible (grow (r ∘ e) j l) (grow (q ∘ e) i l) X ∧
      Tier.block e N = Polar.basis X * Tier.block e M

theorem renew (w : Tier.Stem P C h p M l f q)
    (c : C k) (v : ∀ i, C i → q i % 2 = r i % 2)
    (u : g k = 1 ∧ ∀ i, C i → g i ≠ 0 → r k ≤ r i)
    {b : V → ℤ} (t : Arbor.Shift C k r b l) (z : Retuned C h k l q r M N) :
    Tier.Stem P C k b N l g r := by
  refine ⟨w.positive,c,w.ordinary,?_,u,t,?_,?_⟩
  · intro i e; rw [←v _ c,← v _ e,←w.parity _ c,←w.parity _ e]
  · intro U _ _ e s
    obtain ⟨i,a⟩ := s.fill _ w.center
    obtain ⟨j,d⟩ := s.fill _ c
    obtain ⟨X,y,z,u⟩ := z.basis s i j a d
    exact (relation P e y u).ordinary (k:=j) (h:=i) (l:=l) ⟨y.preserves,z.preserves⟩ w.positive (w.base s)
  intro U _ _ e s j d
  obtain ⟨i,a⟩ := s.fill _ w.center
  obtain ⟨X,y,z,u⟩ := z.basis s i j a d
  have m := (relation P e y u).good (k:=j) (h:=i) (l:=l)
    ⟨y.preserves,z.preserves⟩ w.positive (w.base s) (w.good s a)
  rwa [P.rise _ _ _ _ _ (t.view s d)] at m

end Conform

end
end FastLDMI.Gliding
