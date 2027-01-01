import FastLDMI.Tier.Rewrite.Support

/-! # The physical selection and the constant term of a local chart -/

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


/-- The terminal prices are read before any pair or terminal is flipped. -/
structure Selection (V K : Type) where
  book : Book V K
  pick : Finset V
  terminal : V → ℤ

namespace Selection
variable (S : Selection V K)

def updated (o : V → ℤ) : Book V K :=
  {S.book with pay := flipPrice S.book.pay S.pick, offset := o}

def amount (i : V) :=
  if S.book.mate i = i then S.terminal i else S.book.pay i

def bill (i : V) := if i ∈ S.pick then S.amount i else 0

def Together (C : V → Prop) :=
  ∀ i, C i → (i ∈ S.pick ↔ S.book.mate i ∈ S.pick)

end Selection

variable {S : Selection V K}

structure Fits (S : Selection V K) (C : V → Prop) (P : Book V K) : Prop where
  mate : ∀ i, C i → S.book.mate i = P.mate i
  pay : ∀ i, C i → S.book.pay i = P.pay i
  invol : ∀ i, C i → S.book.mate (S.book.mate i) = i

def tally (o q : V → ℤ) (i : V) := q i + 2*o i

def Balanced (S : Selection V K) (C : V → Prop) (P : Book V K)
    (o q p : V → ℤ) : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V}, Span C a →
    (∑ i, tally P.offset q (a i)) =
      ∑ i, (tally o p (a i) + 2*S.bill (a i))

section
omit [Fintype V] [DecidableEq V] [Field K]

theorem Fits.sub (g : Fits S C P) (e : ∀ i, E i → C i) :
    Fits S E P :=
  ⟨fun i u => g.mate i (e i u),fun i u => g.pay i (e i u),fun i u => g.invol i (e i u)⟩

theorem Fits.congr (g : Fits S C P) (m : ∀ i, C i → P.mate i = P₀.mate i)
    (r : ∀ i, C i → P.pay i = P₀.pay i) : Fits S C P₀ :=
  ⟨fun i u => (g.mate i u).trans (m i u),fun i u => (g.pay i u).trans (r i u),g.invol⟩

end

section
omit [Fintype V] [Field K]

theorem Balanced.by_point (u : ∀ i, C i →
    tally P.offset q i = tally o p i + 2*S.bill i) : Balanced S C P o q p :=
  fun s => sum_congr rfl fun i _ => u _ (s.mem i)

theorem Balanced.congr {t' : V → ℤ} (u : Balanced S C P o q p)
    (l : ∀ i, C i → q i = w i) (r : ∀ i, C i → p i = t' i)
    (s : ∀ i, C i → o i = o' i) : Balanced S C P o' w t' := by
  intro U _ _ a e
  have f := u e
  simp only [tally,fun i => l _ (e.mem i),fun i => r _ (e.mem i),fun i => s _ (e.mem i)] at f
  exact f

end

end
end FastLDMI.Tier.Rewrite
