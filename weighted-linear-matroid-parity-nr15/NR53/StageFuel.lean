import NR53.Joins

/-! Count the remaining strict price comparisons at fixed pins.
Moving one price down and its pin up can make them equal once. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Stages
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
namespace Stage
variable {a b c : Stage I} {p q : I → ℤ}

def higher (a : Stage I) (p : I → ℤ) :=
  univ.filter (fun i => a.level i = 2 ∧ p (a.pin i) < p i)

def fuel (a : Stage I) (p : I → ℤ) :=
  (Fintype.card I+1)*a.credit + (a.higher p).card

theorem ceiling : a.fuel p ≤ 7*Fintype.card I*(Fintype.card I+1) := by
  have y := a.bound
  have w := card_le_univ (a.higher p)
  unfold fuel
  nlinarith

theorem change (h : b.credit < a.credit) : b.fuel q < a.fuel p := by
  have w := card_le_univ (b.higher q)
  have e := Nat.mul_le_mul_left (Fintype.card I+1) h
  unfold fuel
  change _ * (b.credit+1) ≤ _ at e
  rw [Nat.mul_add,Nat.mul_one] at e
  omega

omit [Fintype I] [DecidableEq I] in
theorem same_ext (h : ∀ i, b.Same a i) : b = a := by
  have r := funext fun i => (h i).1
  have s := funext fun i => (h i).2
  cases b; cases a; congr

def Overtake (a : Stage I) (q : I → ℤ) :=
  ∃ i, a.level i = 2 ∧ a.pin i ≠ i ∧ q (a.pin i) = q i

theorem progress (s : a.Opens b) (t : b.Joins c)
    (move : ∀ i, a.level i = 2 → a.pin i ≠ i →
      q i - q (a.pin i) < p i - p (a.pin i))
    (event : c = a → a.Overtake q) : c.fuel q < a.fuel p := by
  rcases (t.pay.1.trans s.pay.1).eq_or_lt with h|h
  · have eq : c = a := (same_ext (t.pay.2 (le_antisymm t.pay.1 (s.pay.1.trans h.ge)))).trans
      (same_ext (s.pay.2 (le_antisymm s.pay.1 (h.ge.trans t.pay.1))))
    obtain ⟨i,u,r,w⟩ := event eq
    subst c
    refine Nat.add_lt_add_left (card_lt_card ⟨?_,?_⟩) _
    · intro j v
      rw [higher,mem_filter] at v ⊢
      have n : a.pin j ≠ j := fun l => (lt_irrefl _ (by rw [l] at v; exact v.2.2))
      have := move j v.2.1 n
      exact ⟨v.1,v.2.1,by omega⟩
    · intro sub
      have d := move _ u r
      have m : i ∈ a.higher p := mem_filter.mpr ⟨mem_univ _,u,by omega⟩
      exact (mem_filter.mp (sub m)).2.2.ne w
  · exact change h

end Stage
end NR53.Stages
