import FastLDMI.MM.Core
import Mathlib.Data.List.FinRange

/-!
# Cost-preserving implementation of consecutive suffixes

A forward range carries an offset and a remaining count. The proof-only
list `span` is the contents of that descriptor. The three scalar operations
on a nonempty step are the zero test, decrement, and increment. The base
case receives a result already including its zero test. Each instance
states which concrete body pays for all the other instructions.
-/
namespace FastLDMI.Audit.Intervals
open MM (Result)
variable {n m i : ℕ} {A : Type}

def span (n m i : ℕ) (h : i+m ≤ n) : List (Fin n) :=
  (List.finRange m).map (fun j => ⟨i+j.val,by omega⟩)

theorem succ (h : i+(m+1) ≤ n) :
    span n (m+1) i h = ⟨i,by omega⟩ :: span n m (i+1) (by omega) := by
  simp only [span,List.finRange_succ,List.map_cons,List.map_map,Fin.val_zero,Nat.add_zero]
  congr 2
  funext j
  exact Fin.ext (by simp only [Function.comp_apply,Fin.val_succ]; omega)

theorem all (n : ℕ) : span n n 0 (Nat.zero_add n).le = List.finRange n := by
  have e : (fun j : Fin n => (⟨0+j.val, by omega⟩ : Fin n)) = id := by
    funext j; exact Fin.ext (by simp)
  rw [span,e,List.map_id]

def walk (base : Result A) (step : Fin n → A → Result A) :
    (m i : ℕ) → i+m ≤ n → Result A
  | 0,_,_ => base
  | m+1,i,h =>
    let t := walk base step m (i+1) (by omega)
    let u := step ⟨i,by omega⟩ t.value
    ⟨u.value,1+1+1+t.cost+u.cost⟩

def over (base : Result A) (step : Fin n → A → Result A) :=
  walk base step n 0 (Nat.zero_add n).le

theorem realize (f : List (Fin n) → Result A) (base : Result A)
    (step : Fin n → A → Result A)
    (stop : f [] = base)
    (next : ∀ i l, f (i::l) =
      let t := f l
      let u := step i t.value
      ⟨u.value,1+1+1+t.cost+u.cost⟩) :
    over base step = f (List.finRange n) := by
  have e : ∀ m i (h : i+m ≤ n), walk base step m i h = f (span n m i h) := by
    intro m
    induction m with
    | zero => intro i h; exact stop.symm
    | succ m ih =>
      intro i h
      rw [walk,succ,next,ih]
  rw [over,e,all]

end FastLDMI.Audit.Intervals
