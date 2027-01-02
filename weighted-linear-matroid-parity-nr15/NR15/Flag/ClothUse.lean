import NR15.Flag.ClothCost
import NR15.Flag.BayStream
import NR15.Flag.DebtTariff

/-! The dimension of a single replay counts distinct physical rows, plus
all emitted gates. Each light strip is charged at most twice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x} {c : Bool}
open NR15.Flag.Ordered

def allot (p : Level.Sound n x) (q : Slot x) (c : Bool) (d : ℕ) :=
  piece p (cell p q (clock p q d)) c

theorem stamp_sum (p : Level.Sound n x) (q : Slot x) (c : Bool)
    (u : k ≤ pos p q+1) :
    ∑ t ∈ range (time p q k), allot p q c t ≤
      2*∑ j ∈ range k, piece p (cell p q j) c := by
  induction k with
  | zero => simp [(regular p q).start]
  | succ k ih =>
    have l : k ≤ pos p q := Nat.le_of_succ_le_succ u
    have a := (regular p q).inc k u
    have b := (regular p q).short k u
    let y := time p q (k+1) - time p q k
    have g : y ≤ 2 := by unfold y;omega
    have m : time p q (k+1) = time p q k + y := (Nat.add_sub_of_le a.le).symm
    rw [m,sum_range_add,sum_range_succ (n:=k),Nat.mul_add]
    refine Nat.add_le_add (ih (by omega)) ?_
    rw [sum_congr (g:=fun _ => piece p (cell p q k) c) rfl (fun j h => by
      rw [allot,clock_eq l (Nat.le_add_right _ _)
        ((Nat.add_lt_add_left (mem_range.mp h) _).trans_eq m.symm)])]
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ g

theorem allotted (p : Level.Sound n x) (q : Slot x) (c : Bool) :
    Debt.use 0 (finish p q) (allot p q c) ≤ 18*rows p q c := by
  have e := (stamp_sum p q c le_rfl).trans
    (Nat.mul_le_mul_left _ (pieces p q c))
  simpa [Debt.use,finish,← mul_assoc] using e

theorem located (h₁ : under p q r) (w : d < width r) :
    allot p q c (start p r+d) = piece p r c := by
  have e : time p q (pos p r) = start p r := h₁.prefix_time (Nat.le_succ _)
  have f : time p q (pos p r+1) = start p r + width r :=
    (h₁.prefix_time le_rfl).trans (local_span p r)
  rw [allot,clock_eq h₁.time (by omega) (by omega),cell_here h₁]

theorem allowance {Y : Mem ℕ} {S : ℕ}
    (l₀ : k + b ≤ finish p q)
    (g : ∀ j < b, Y j ≤ S*allot p q c (k+j)) :
    (∑ j ∈ range b, Y j) ≤ 18*S*rows p q c := by
  have w := (Debt.use_mono (q:=allot p q c) (o:=0) (n:=finish p q)
    (Nat.zero_le k) (by rw [zero_add];exact l₀ : k+b ≤ 0+finish p q)).trans
      (allotted p q c)
  refine (sum_le_sum (fun j l => g j (mem_range.mp l))).trans ?_
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left S w).trans_eq (by ring)

end NR15.Flag.Aux.Ridge

