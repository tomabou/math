import NR15.Flag.CoastLoss
/-! Suffix estimate for any visibility certificate with a telescoping
number of visits. The same estimate will serve the two colour
traversals and both directions of the physical correction. -/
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

variable {L : Type} {B : Finset L} {ν : L → Fin n}

def amount (p : Level.Sound n x) (ν : L → Fin n) (B : Finset L) (q : Slot x) (i : ℕ) :=
  #(share p ν B (cell p q i))
def Clean (p : Level.Sound n x) (ν : L → Fin n) (B : Finset L) (Z : Set (Fin n)) :=
  ∀ r, ¬(share p ν B r).Nonempty → Disjoint (Body p r : Set (Fin n)) Z

def gone (p : Level.Sound n x) (u : Log) (ν : L → Fin n) (B : Finset L) (q : Slot x) :=
  Debt.PaidThrough.gone (cut p u q) (pos p q + 1) (amount p ν B q)

variable (c : Clean p₀ ν B Z)
include g₀ a p₀ p₁ c
theorem gone_count (q : Slot x) :
    #(gone p₀ u ν B q) ≤ #(claims p₀ u Z q)+1 := by
  let s := gone p₀ u ν B q
  let w := s.erase (cut p₀ u q)
  have k (j) (y : j ∈ w) : cut p₀ u q < j ∧ j ≤ pos p₀ q := by
    obtain ⟨b,v⟩ := mem_erase.mp y
    have t := mem_Ico.mp (mem_filter.mp v).1
    omega
  have e : #w ≤ #(claims p₀ u Z q) := by
    refine card_le_card_of_injOn (cell p₀ q) ?_ ?_
    · intro j h
      obtain ⟨m,b⟩ := k j h
      have v := (current b).1
      refine mem_filter.mpr ⟨mem_cone.mpr v,lost p₀ p₁ g₀ a v ?_,c _ ?_⟩
      · rwa [(current b).2]
      exact not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp (mem_erase.mp h).2).2)
    intro i b j d r
    have e := (current (k i b).2).2
    rw [r,(current (k j d).2).2] at e
    exact e.symm
  apply le_trans _ (Nat.add_le_add_right e 1)
  by_cases h : cut p₀ u q ∈ s
  · exact (card_erase_add_one h).ge
  unfold w
  rw [erase_eq_of_notMem h]
  exact Nat.le_succ _

theorem released {X : Debt.Rule} {steps : ℕ → ℕ}
    (b : Debt.PaidThrough X (load N R p₀ q) (N*h)
      (pos p₀ q+1) (cut p₀ u q) steps (amount p₀ ν B q)) :
    Debt.value X (load N R p₀ q) (N*h) (steps (cut p₀ u q))
      (steps (pos p₀ q+1) - steps (cut p₀ u q)) ≤
      5*load N R p₀ q + 2*waste N R p₀ u Z q + N*h*#(share p₀ ν B q) := by
  have y := b.released (bound_cut p₀ u q)
  have z : 2 * #(gone p₀ u ν B q) * load N R p₀ q ≤
      2*waste N R p₀ u Z q + 2*load N R p₀ q := by
    unfold waste
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by have := gone_count p₀ p₁ g₀ a c q;omega)
  rw [Nat.add_sub_cancel,amount,cell_here (under.self p₀ q)] at y
  unfold gone at z
  omega

end NR15.Flag.Aux.Ridge

