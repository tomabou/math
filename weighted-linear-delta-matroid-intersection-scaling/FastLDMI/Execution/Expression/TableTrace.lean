import FastLDMI.Execution.Expression.TagTrace

/-! Follow the actual writer, including each body evaluation. This passes the field-operation restriction to both the table and bitmap views. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

theorem countUp_ring {p : B → Fin m → Evaluation B} (u : ∀ y i, RingTrace (p y i))
    (n i : ℕ) (h : i+n ≤ m) (a : B) :
    RingTrace (countUp p n i h a) := by
  unfold RingTrace at *
  induction n generalizing i a with
  | zero => rfl
  | succ n ih => simp [countUp,u,ih,ringEvent]

theorem entryArray_ring {p : Fin m → Evaluation B} (h : ∀ i, RingTrace (p i)) :
    RingTrace (numberTable p) := by
  letI := addressEq (numberRange m)
  have a : ∀ y i, RingTrace (deposit p y i) := fun _ i => h i
  have t := countUp_ring a m 0 (zero_add m).le (fun _ => none)
  unfold RingTrace at t ⊢
  rw [(numberFill_view p).1]
  simp only [numberFill,List.all_append,t]
  rfl

theorem entryMask_ring {p : Fin m → Evaluation Bool} (h : ∀ i, RingTrace (p i)) :
    RingTrace (numberMask p) := by
  unfold RingTrace
  rw [(numberMask_view p).2]
  exact entryArray_ring h

theorem entryTable_ring (k : Key I) {p : I → Evaluation B} (h : ∀ i, RingTrace (p i)) :
    RingTrace (entryTable k p) := by
  induction k with
  | ix => exact entryArray_ring h
  | sum a b u v =>
    have e := u (p:=fun i => p (.inl i)) (fun i => h (.inl i))
    have r := v (p:=fun i => p (.inr i)) (fun i => h (.inr i))
    unfold RingTrace at e r ⊢
    simp only [entryTable,List.all_append,e,r]
    rfl

theorem entrySum_ring {p : Fin m → Evaluation K} (h : ∀ i, RingTrace (p i)) :
    RingTrace (entrySum p) := by
  have e (a : K) (l : List (Fin m)) : RingTrace (entryReduce p a l) := by
    unfold RingTrace at *
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => simp [entryReduce,h,ih,ringEvent]
  unfold RingTrace at e ⊢
  simp only [entrySum,List.all_append,e]
  rfl

end FastLDMI.Steps
