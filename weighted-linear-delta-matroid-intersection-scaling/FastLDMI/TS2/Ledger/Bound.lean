import FastLDMI.TS2.Ledger.Levels

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Ledger

open Small Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D S : Finset V} {h i j : V} {φ : V → K} {l : ℤ} {g : V → V}
    {a n m N : ℕ}

theorem amortize (b : Arbor.Branch P (inside C) h q M l φ x L)
    (v : Spoke.Top C x.m i) (e : m + (part C x.m i).card = C.card + 1) :
    charge C x.m (sons C x.m) + 8*(m+2) ≤ cost C := by
  have r := split b.low v
  rw [mul_assoc] at r
  have w := plus (show 0 < C.card from card_pos.mpr ⟨_,b.center⟩)
  have s := Small.strict b
  have r₀ := card_le_card (smaller C x.m i)
  unfold charge
  omega

theorem base (b : Surface P (inside C) x L) :
    charge C x.m (sons C x.m) ≤ 64*C.card*(Depot.level C+2) := by
  have per : ∀ i ∈ sons C x.m, cost (part C x.m i)+1 ≤
      64*(part C x.m i).card*(Depot.level C+2) := by
    intro i t
    have h := plus (card_pos.mpr ⟨_,childAt t⟩)
    rw [←mul_assoc] at h
    have w := Nat.mul_le_mul_left (64*(part C x.m i).card)
      (Nat.add_le_add_right (Depot.height (smaller C x.m i)) 2)
    omega
  have t := sum_le_sum per
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,←sum_mul,←mul_sum,partition b] at t
  exact t

theorem tree (C : Finset V) : cost C ≤ 64*C.card*(Depot.level C+2) := by
  rw [mul_assoc,cost]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem charge_cons (C : Finset V) (g : V → V) (p : i ∉ S) :
    charge C g (insert i S) = cost (part C g i)+1+charge C g S := by
  simp only [charge,total,sum_insert p,card_insert_of_notMem p]
  omega

end Ledger

end
end FastLDMI.TS2
