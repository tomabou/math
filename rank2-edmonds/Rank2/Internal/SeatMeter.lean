import Rank2.Internal.Counters
import Rank2.Forest.Memory

/-!
# Integer accounting for history decisions

Natural sums, cardinalities of Boolean masks and integer logarithms
use ordinary instructions. In a logarithm the tested powers of two
are fixed by the dimension, independently of the supplied count.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History.Meter
open Internal Forest
open scoped Classical
variable {m p b k i w : ℕ} {I : Type} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {W : Wire} {x : W K}

def totalList (f : I → Code W Index) : List I → Code W Index
  | [] => .number 0
  | i::l => .plus (f i) (totalList f l)

theorem totalList_ok {f : I → Code W Index} {r : I → ℕ}
    (hf : ∀ i, Cost g (f i) x (r i) w 0) (l : List I) (hl : l.Nodup) :
    Cost g (totalList f l) x (∑ i ∈ l.toFinset, r i) (l.length*(w+1)+1) 0 := by
  induction l with
  | nil =>
    rw [totalList,List.toFinset_nil,Finset.sum_empty,List.length_nil,Nat.zero_mul]
    exact Cost.number _ _ 0
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    rw [totalList,List.toFinset_cons,Finset.sum_insert (by simpa using hn),
      List.length_cons,Nat.succ_mul]
    exact ((hf _).plus (ih hd)).weaken (by omega) le_rfl

variable [Fintype I]

def total (f : I → Code W Index) := totalList f Finset.univ.toList

theorem total_ok {f : I → Code W Index} {r : I → ℕ}
    (hf : ∀ i, Cost g (f i) x (r i) w 0) :
    Cost g (total f) x (∑ i, r i) (Fintype.card I*(w+1)+1) 0 := by
  have hh := totalList_ok hf Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.toList_toFinset,Finset.length_toList,Finset.card_univ] at hh
  exact hh

def tally (a : I → Bool) : Code W Index :=
  total fun i => .cond (.flag (a i)) (.number 1) (.number 0)

theorem tally_ok (g : Gauge K) (x : W K) (a : I → Bool) :
    Cost g (tally a) x (Charge.number a) (4*Fintype.card I+1) 0 := by
  rw [←Charge.sum_unit,Nat.mul_comm 4]
  apply total_ok (w:=3)
  intro i
  cases he : a i with
  | true => exact (Cost.flag g x true).cond (Cost.number g x 1)
  | false => exact (Cost.flag g x false).cond (Cost.number g x 0)

theorem count_ok (g : Gauge K) (x : W K) (a : Support m) :
    Cost g (tally a) x (count a) (4*m+1) 0 := by
  have ht := tally_ok g x a
  rw [Fintype.card_fin] at ht
  exact ht

def logarithm : ℕ → Code Index Index
  | 0 => .number 0
  | k+1 => .cond (.le (.number (2^(k+1))) .arg) (.number (k+1)) (logarithm k)

theorem logarithm_ok (g : Gauge K) (i : ℕ) (h : Nat.log 2 i ≤ k) :
    Cost g (logarithm k) i (Nat.log 2 i) (3*k+1) 0 := by
  induction k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h,logarithm]
    exact Cost.number _ _ _
  | succ k ih =>
    have hx := Cost.arg (A:=Index) (x:=i) (g:=g) (h:=0) trivial
    have ht := (Cost.number g (A:=Index) i (2^(k+1))).le hx
    rw [logarithm]
    by_cases he : 2^(k+1) ≤ i
    · have heq := le_antisymm h (Nat.le_log_of_pow_le (by decide) he)
      rw [heq]
      exact (ht.pos he (Cost.number _ _ _)).weaken (by omega) le_rfl
    have hm := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) (lt_of_not_ge he)
    exact (ht.neg he (ih (by omega))).weaken (by omega) le_rfl

theorem log_short (m : ℕ) : 2 * Nat.log 2 m ≤ m := by
  have h (k : ℕ) : 2*k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      cases k with
      | zero => decide
      | succ k => omega
  by_cases hm : m = 0
  · simp [hm]
  exact (h _).trans (Nat.pow_log_le_self 2 hm)

end Rank2.Local.History.Meter
