import FastLDMI.HI.Effort

/-!
# Linear-time stable rank passes, part 1

One pass prepares a histogram, then turns it into starting offsets
by a left-to-right offsets loop. The arrays are local to the loop.
-/
namespace FastLDMI.HI.Bins
open LDMI Finset

variable {U : Type} {k : U → ℕ} {x : U} {l : List U} {n i : ℕ}

def peak (k : U → ℕ) (l : List U) := l.foldr (fun x v => max (k x) v) 0

theorem peak_le (h : ∀ x ∈ l, k x ≤ n) : peak k l ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    exact max_le (h x List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem le_peak (m : x ∈ l) : k x ≤ peak k l := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact le_max_left ..
    exact (ih m).trans (le_max_right ..)

def bump (c : ℕ → ℕ) (i : ℕ) := Function.update c i (c i+1)

def histogram (k : U → ℕ) (l : List U) :=
  l.foldr (fun x c => bump c (k x)) (fun _ => 0)

def offsets (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n+1 =>
    let p := offsets c n
    Function.update p (n+1) (p n + c n)

variable [DecidableEq U]

theorem tally (k : U → ℕ) (distinct : l.Nodup) (i : ℕ) :
    histogram k l i = (l.toFinset.filter (fun x => k x = i)).card := by
  induction l with
  | nil => simp [histogram]
  | cons x l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp distinct
    change bump (histogram k l) (k x) i = _
    rw [List.toFinset_cons,filter_insert,bump]
    by_cases e : k x = i
    · rw [e,if_pos rfl,Function.update_self,ih d,card_insert_of_notMem (by simp [n])]
    rw [if_neg e,Function.update_of_ne (Ne.symm e),ih d]

theorem progress (k : U → ℕ) (s : Finset U) (i : ℕ) :
    (s.filter (fun x => k x < i+1)).card =
      (s.filter (fun x => k x < i)).card + (s.filter (fun x => k x = i)).card := by
  have eq : s.filter (fun x => k x < i+1) =
      s.filter (fun x => k x < i) ∪ s.filter (fun x => k x = i) := by
    ext x
    simp only [mem_filter,mem_union]
    grind
  rw [eq,card_union_of_disjoint (disjoint_filter.mpr (fun _ _ lt => lt.ne))]

theorem prefix_count (k : U → ℕ) (distinct : l.Nodup) (h : i ≤ n) :
    offsets (histogram k l) n i = (l.toFinset.filter (fun x => k x < i)).card := by
  induction n generalizing i with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp [offsets]
  | succ n ih =>
    rw [offsets]
    rcases eq_or_ne i (n+1) with rfl|ne
    · rw [Function.update_self,ih le_rfl,tally _ distinct,progress]
    rw [Function.update_of_ne ne,ih (by omega)]

end FastLDMI.HI.Bins
