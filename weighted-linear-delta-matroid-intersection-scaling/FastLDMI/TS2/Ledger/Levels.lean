import FastLDMI.TS2.Loom.Request
import FastLDMI.TS2.Rates.Request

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

def cost (C : Finset V) := 64*(C.card*(Depot.level C+2)-1)

def total (C : Finset V) (g : V → V) (S : Finset V) := ∑ i ∈ S, cost (part C g i)

def charge (C : Finset V) (g : V → V) (S : Finset V) := total C g S + S.card

theorem plus (h : 0 < C.card) : cost C + 64 = 64*(C.card*(Depot.level C+2)) := by
  have a := Nat.mul_pos h (show 0 < Depot.level C+2 by omega)
  rw [cost]
  omega

theorem leaf (h : 0 < C.card) : 8 ≤ cost C := by
  have p := plus h
  have w := Nat.mul_le_mul_right (Depot.level C+2) (show 1 ≤ C.card from h)
  rw [one_mul] at w
  omega

theorem child (v : Spoke.Top C g h) (u : i ∈ sons C g) :
    cost (part C g i) + 64 + 64*(part C g i).card ≤
    64*(part C g i).card*(Depot.level C+2) + if i = h then 64*(part C g i).card else 0 := by
  have j := card_pos.mpr ⟨_,childAt u⟩
  rw [plus j,←mul_assoc]
  by_cases e : i = h
  · rw [if_pos e]
    have k := Depot.height (smaller C g i)
    gcongr
  rw [if_neg e,add_zero]
  have w := Depot.above j (Depot.gap v u e)
  have t := Nat.mul_le_mul_left (64*(part C g i).card)
    (show Depot.level (part C g i)+2+1 ≤ Depot.level C+2 by omega)
  simpa only [Nat.mul_add,Nat.mul_one] using t

theorem split (b : Surface P (inside C) x L) (v : Spoke.Top C x.m i) :
    total C x.m (sons C x.m) + (sons C x.m).card*64 + 64*C.card ≤
    64*C.card*(Depot.level C+2) + 64*(part C x.m i).card := by
  have r := sum_le_sum (s:=sons C x.m) (fun _ k => child v k)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,
    ←sum_mul,←mul_sum,partition b,sum_ite_eq',if_pos v.1] at r
  exact r

end Ledger

end
end FastLDMI.TS2
