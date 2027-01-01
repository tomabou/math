import FastLDMI.Tier.Rewrite.Dual

/-! # Numerical balance of a complete pair selection -/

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

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}

variable {R W X : Matrix V V K}


structure Selected (S : Selection V K) (C : V → Prop) (P : Book V K) (Y : Bin V K)
    (h : V) (q p : V → ℤ) (M N : Polar.Change V K) (X L R J B : Matrix V V K)
    (D : Finset V) : Prop extends Boundary S C P q p M N J B D where
  atom : Atom P Y C M X L
  old : Pair (P.plain X) C h q L R J
  active : ∀ i, C i → (i ∈ S.pick ↔ i ∈ D)
  full : ∀ i, C i → (i ∈ D ↔ h ∈ D)

namespace Selected
variable (g : Selected S C P Y h q p M N X L R J B D)
include g

theorem duo : Duo C S.book.mate h := by
  have b : Duo C P.mate h := ⟨g.old.two,g.old.ne,g.old.returnTo⟩
  exact ⟨fun i => by rw [g.mate _ b.here]; exact b.two i,by rw [g.mate _ b.here]; exact b.ne,
    g.invol _ b.here⟩

theorem together : S.Together C := by
  intro i c
  have t : C (S.book.mate i) := by
    rw [g.mate _ c]; exact (g.atom.pair g.old).mate _ c
  rw [g.active _ c,g.active _ t,g.full _ c,g.full _ t]

theorem amount : q h + q (S.book.mate h) = S.book.pay h + S.book.pay (S.book.mate h) := by
  rw [g.pay _ g.duo.here,g.pay _ g.duo.there,g.mate _ g.duo.here]
  exact g.old.amount

theorem new_amount : p h + p (S.book.mate h) =
    (S.updated 0).pay h + (S.updated 0).pay (S.book.mate h) := by
  have t := g.amount
  simp only [Selection.updated,g.price _ g.duo.here,g.price _ g.duo.there,flipPrice,
    g.active _ g.duo.here,g.active _ g.duo.there,g.full _ g.duo.there]
  split <;> omega

theorem balanced : Balanced S C P 0 q p := by
  intro U _ _ a s
  obtain ⟨i,c⟩ := s.fill _ g.duo.here
  obtain ⟨j,y⟩ := s.fill _ g.duo.there
  have b : S.book.mate (S.book.mate h) ≠ S.book.mate h := by rw [g.duo.invol]; exact g.duo.ne
  have t := g.amount
  rw [g.duo.two_sum s c y,g.duo.two_sum s c y,c,y]
  simp only [tally,g.atom.zero _ g.duo.here,g.atom.zero _ g.duo.there,
    Selection.bill,Selection.amount,Pi.zero_apply,if_neg g.duo.ne.symm,if_neg b,
    g.price _ g.duo.here,g.price _ g.duo.there,flipPrice,
    g.active _ g.duo.here,g.active _ g.duo.there,g.full _ g.duo.there]
  split <;> omega

theorem parity : p h % 2 = p (S.book.mate h) % 2 := by
  rw [g.toBoundary.parity g.duo.here,g.toBoundary.parity g.duo.there,g.mate _ g.duo.here]
  exact g.old.parity

theorem unit (s : Span C a) : IsUnit (R.submatrix a a).det := by
  rw [←show L.submatrix a a = R.submatrix a a from
    Matrix.ext fun i j => g.old.read _ _ (s.mem i) (s.mem j)]
  exact g.old.unit s

end Selected

end
end FastLDMI.Tier.Rewrite
