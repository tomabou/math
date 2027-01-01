import FastLDMI.Audit.PriceOrder.Run

/-!
Noninterference of key magnitudes. The entire program, including each
address, each inspected branch and every counter, is unchanged when
the individual keys are replaced with keys inducing the same order.
-/

namespace FastLDMI.PriceOrder
variable {V A : Type} {q r : V → ℤ}

def replace (r : V → ℤ) : Op V → Op V
  | .key i _ => .key i (r i)
  | .compare i j _ _ b => .compare i j (r i) (r j) b
  | o => o

def repriced (r : V → ℤ) (a : Run V A) : Run V A :=
  ⟨a.value,a.log.map (replace r)⟩

def SameOrder (q r : V → ℤ) := ∀ i j, q i ≤ q j ↔ r i ≤ r j

theorem test_order (h : SameOrder q r) (i j : V) :
    repriced r (test q i j) = test r i j := by
  have z : decide (q i ≤ q j) = decide (r i ≤ r j) := decide_eq_decide.mpr (h i j)
  simp only [repriced,test,List.map_cons,List.map_nil,replace,z]

theorem count_order (r : V → ℤ) (l : List V) :
    (count l).log.map (replace r) = (count l).log := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [count]
    simp only [List.map_append,List.map_cons,List.map_nil,replace,ih]

theorem cut_order (r : V → ℤ) (k : ℕ) (l : List V) :
    (cut k l).log.map (replace r) = (cut k l).log := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons i l =>
      rw [cut]
      simp only [List.map_append,List.map_cons,List.map_nil,replace,ih]

theorem merge_order (h : SameOrder q r) (k : ℕ) (l w : List V) :
    repriced r (merge q k l w) = merge r k l w := by
  induction k generalizing l w with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons i l =>
      cases w with
      | nil => rfl
      | cons j w =>
        rw [merge,merge,← test_order h i j,← ih l (j::w),← ih (i::l) w]
        cases u : (test q i j).value <;>
          simp only [repriced,u,Bool.false_eq_true,if_false,if_true,List.map_append,
            List.map_cons,List.map_nil,replace]

theorem divide_order (h : SameOrder q r) (k n : ℕ) (l : List V) :
    repriced r (divide q k n l) = divide r k n l := by
  induction k generalizing n l with
  | zero => rfl
  | succ k ih =>
    rw [divide,divide]
    split
    · rfl
    simp only [← ih,← merge_order h,repriced,List.map_append,List.map_cons,
      List.map_nil,replace,cut_order]

theorem invariant (h : SameOrder q r) (l : List V) : repriced r (run q l) = run r l := by
  simp only [run,← divide_order h,repriced,List.map_append,List.map_cons,
    List.map_nil,replace,count_order]

theorem same_result (h : SameOrder q r) (l : List V) : Gliding.sort q l = Gliding.sort r l := by
  rw [← (same q l).eq,← (same r l).eq,← invariant h]
  simp only [Run.result,repriced,List.length_map]

end FastLDMI.PriceOrder
