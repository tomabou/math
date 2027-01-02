import NR15.Flag.CapeChild
/-! The common portion of the two paths starts at position zero.
It has the same dimensions and number of stages in both frames. -/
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

variable {z' : Slot y} (v : Lift p₀ p₁ u σ q z)

namespace Lift
include v g₀ a

theorem other (w : Lift p₀ p₁ u σ r z) : q = r := by
  have t : hub p₀ q = hub p₀ r := a.injective
    (v.survives p₀ p₁ g₀ a (home _ _)) (w.survives p₀ p₁ g₀ a (home _ _))
    (v.pin.symm.trans w.pin)
  have h := v.start.2
  rw [t] at h
  have m : top q = top r := Nat.add_right_cancel (h.symm.trans w.start.2)
  exact common p₀ le_rfl (depth p₀ q) m.ge (m.le.trans (depth p₀ r)) t

theorem time : pos p₀ q = pos p₁ z := by
  induction q using WellFounded.induction (measure (pos p₀)).wf generalizing z with
  | h q ih =>
    by_cases j : 0 < pos p₀ q
    · obtain ⟨r,l⟩ := line.exists_iff.mpr j
      obtain ⟨s,k⟩ := relocate p₀ p₁ g₀ a (v.child_kept p₀ p₁ g₀ a l.1)
      rw [l.next,(v.lower p₀ p₁ g₀ a l k).next,ih r _ k]
      change pos p₀ r < pos p₀ q
      rw [l.next];omega
    have w : ¬0 < pos p₁ z := by
      intro h
      obtain ⟨z',b⟩ := line.exists_iff.mpr h
      obtain ⟨r,e,_⟩ := v.lower_back p₀ p₁ g₀ a b
      exact j (line.exists_iff.mp ⟨r,e⟩)
    omega

theorem slice (h : k ≤ pos p₀ q) :
    Lift p₀ p₁ u σ (cell p₀ q k) (cell p₁ z k) := by
  induction q using WellFounded.induction (measure (pos p₀)).wf generalizing z with
  | h q ih =>
    rcases lt_or_eq_of_le h with t|t
    · obtain ⟨r,l⟩ := line.exists_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) t)
      obtain ⟨s,w⟩ := relocate p₀ p₁ g₀ a (v.child_kept p₀ p₁ g₀ a l.1)
      have b := v.lower p₀ p₁ g₀ a l w
      have k₀ : k ≤ pos p₀ r := Nat.le_of_lt_succ (t.trans_eq l.next)
      have k₁ := k₀.trans_eq (w.time p₀ p₁ g₀ a)
      have e (p : Level.Sound n x) {q r} (l : line p q r) (t : k ≤ pos p r) :
          cell p q k = cell p r k := by
        have D := current (t.trans l.under.time)
        exact D.1.equal_time (l.under.trans (current t).1) (D.2.trans (current t).2.symm)
      rw [e p₀ l k₀]
      have c := current (k₁.trans b.under.time)
      rw [c.1.equal_time (b.under.trans (current k₁).1) (c.2.trans (current k₁).2.symm)]
      exact ih r (show pos p₀ r < pos p₀ q by rw [l.next];omega) w k₀
    rw [t,cell_here (under.self p₀ q),v.time p₀ p₁ g₀ a,cell_here (under.self p₁ z)]
    exact v

end Lift
end NR15.Flag.Aux.Ridge

