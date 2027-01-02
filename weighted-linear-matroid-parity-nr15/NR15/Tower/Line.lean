import NR15.Rim.Drive
import NR15.Height.Total
import NR53.TieLabIssued
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tower

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR15.Ridge NR15.Crown
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x : Fin n} {a b : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {κ : Archive F (Fin n)} {f : ℕ → ℕ}


def bay (c : Deck F n) (l : ℕ) (i : Fin n) :=
  {j | c.pin j = c.pin i ∧ j ∈ zone c l i}

structure Label (κ : Archive F (Fin n)) (c : Deck F n) (π : Fin n → ℤ)
    (i : Fin n) (l k : ℕ) : Prop where
  area : ∀ x, κ.zone k x ↔ x ∈ bay c l i
  time : Height.lengthAt κ k = (Ridge.duration (c.pole i) l : ℤ)
  base : Height.beginAt κ k = Crown.base c π l (Ridge.tip c l i)

structure Route (κ : Archive F (Fin n)) (c : Deck F n) (π : Fin n → ℤ) (i : Fin n)
    (l r : ℕ) (f : ℕ → ℕ) : Prop where
  stamp : ∀ d < high c i, l ≤ f d ∧ f d < r ∧ Label κ c π i d (f d)
  gap : ∀ d < high c i, let y := if d = 0 then r else f (d-1)
                       f d < y ∧ ∀ k, f d < k → k < y → ¬κ.zone k i

structure Marked (κ : Archive F (Fin n)) (c : Deck F n) (π : Fin n → ℤ)
    (L : Set (Fin n)) (l r : ℕ) : Prop where
  le : l ≤ r
  line : ∀ i ∈ L, ∃ f, Route κ c π i l r f
  out : ∀ k, l ≤ k → k < r → ∀ i, κ.zone k i → i ∈ L

theorem base0 (z₀ : Pile.Sums i.val (h i)) (e : 0 < (h i).2.1)
    (v : π i = originalPrice i i (p i) (h i)) :
    base (⟨a,h⟩ : Deck F n) π 0 i = p i - (h i).1 := by
  have q : cached (h i) 0 = Pile.prefixAt (h i) (h i).2.1 := by
    rw [Pile.prefixAt,ite_eq_right e.ne'];rfl
  simp only [base,q,v,← z₀.cash_eq,Pile.cash,Phys.adjust,ite_true]
  omega


end NR15.Tower
