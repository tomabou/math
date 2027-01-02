import NR15.Flag.CapeTrim
/-! Retained prefixes agree and define a partial matching on
the old and new chain heads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

def resides (p₀ : Level.Sound n x) (p₁ : Level.Sound m y) (u : Log)
    (σ : Fin n → Fin m) (z : Slot y) := ∃ q, Lift p₀ p₁ u σ q z

def base (p₀ : Level.Sound n x) (p₁ : Level.Sound m y) (u : Log)
    (σ : Fin n → Fin m) (z : Slot y) :=
  #((cone p₁ z).filter (resides p₀ p₁ u σ))

def paired (p₀ : Level.Sound n x) (p₁ : Level.Sound m y) (u : Log)
    (σ : Fin n → Fin m) (q : Slot x) (z : Slot y) :=
  Lift p₀ p₁ u σ (cell p₀ q 0) (cell p₁ z 0)

variable {z' : Slot y}

include p₀ p₁ g₀ a

theorem exists_pair (h : under p₀ q r) (g : under p₁ z z')
    (s : Lift p₀ p₁ u σ r z') : paired p₀ p₁ u σ q z := by
  have k := s.slice p₀ p₁ g₀ a (Nat.zero_le _)
  have c := current (Nat.zero_le (pos p₀ q))
  have d := current (Nat.zero_le (pos p₁ z))
  unfold paired
  rw [c.1.equal_time (h.trans (current (Nat.zero_le _)).1)
    (c.2.trans (current (Nat.zero_le _)).2.symm),
    d.1.equal_time (g.trans (current (Nat.zero_le _)).1)
    (d.2.trans (current (Nat.zero_le _)).2.symm)]
  exact k

include p₀ p₁ g₀ a

theorem transferred (q₀ : root p₀ q) (z₀ : root p₁ z) (h : Lift p₀ p₁ u σ r z') :
    paired p₀ p₁ u σ q z → (under p₀ q r ↔ under p₁ z z') := by
  intro b
  have i := current (Nat.zero_le (pos p₀ q))
  have j := current (Nat.zero_le (pos p₁ z))
  have k := h.slice p₀ p₁ g₀ a (Nat.zero_le _)
  have t := current (Nat.zero_le (pos p₀ r))
  have w := current (Nat.zero_le (pos p₁ z'))
  constructor
  · intro c
    have m := i.1.equal_time (c.trans t.1) (i.2.trans t.2.symm)
    rw [← m] at k
    have l := Lift.one p₀ p₁ b k
    have u := home p₁ (cell p₁ z 0)
    have e := w.1.2.2
    rw [← l] at e
    have k := w.1.2.1
    rw [← l] at k
    exact branches (e u) (j.1.2.2 u) z₀ (k.trans j.1.2.1.symm)
  intro c
  have m := j.1.equal_time (c.trans w.1) (j.2.trans w.2.symm)
  rw [← m] at k
  have l := Lift.other p₀ p₁ g₀ a b k
  have u := home p₀ (cell p₀ q 0)
  have e := t.1.2.2
  rw [← l] at e
  have k := t.1.2.1
  rw [← l] at k
  exact branches (e u) (i.1.2.2 u) q₀ (k.trans i.1.2.1.symm)

end NR15.Flag.Aux.Ridge

