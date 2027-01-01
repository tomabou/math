import FastLDMI.Blocking.Pipe.Tier.CircuitBootArrays

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}


variable [Fintype I] [Fintype X] {w : Zone I X K}
    {α : Panel I} {q : Room w.plan.slot} {p : Pad I} {R : Frame I}

namespace Boot

theorem clear_at {xs : List X} (h : a ∈ xs) :
    (clear (I:=I) (K:=K) xs).value a = blank a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    by_cases e : a = b
    · subst b; rw [clear]; exact Function.update_self ..
    simp only [clear,Function.update_of_ne e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem install_at (t : Function.Injective w.plan.ord) (z : X → Cell I X K) {xs : List I}
    (h : i ∈ xs) : (install w z xs).value (w.plan.ord i) = filled w i := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    by_cases e : i = j
    · subst j; rw [install]; exact Function.update_self ..
    simp only [install,Function.update_of_ne (t.ne e)]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem install_else (w : Zone I X K) (z : X → Cell I X K) (xs : List I)
    (h : ¬ ∃ i, w.plan.ord i = a) : (install w z xs).value a = z a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have u : a ≠ w.plan.ord i := fun e => h ⟨i,e.symm⟩
    simp only [install,Function.update_of_ne u,ih]

theorem hit (t : Function.Injective w.plan.ord) (i : I) :
    (arrays w).value (w.plan.ord i) = filled w i := install_at t _ (w.dia.contains i)

theorem miss (h : ¬ ∃ i, w.plan.ord i = a) :
    (arrays w).value a = blank a := by
  unfold arrays
  simp only [install_else w _ _ h]
  exact clear_at (w.dex.contains a)

/-- Interpret the Boolean arrays as masks. Each address was written by
the two passes above, and lookup only reads its own flag. -/
def used (z : X → Cell I X K) : Finset X := {a | (z a).used = true}
def listed (z : X → Cell I X K) : Finset X := {a | (z a).listed = true}
def keys (z : X → Cell I X K) := fun a => (z a).key
def rows (z : X → Cell I X K) := fun a => (z a).row
def marks (z : X → Cell I X K) := fun a => (z a).mark

theorem used_eq (t : Function.Injective w.plan.ord) :
    used (arrays w).value = w.active := by
  ext a
  by_cases h : ∃ i, w.plan.ord i = a
  · obtain ⟨i,rfl⟩ := h
    simp [used,hit t,filled,Zone.active,t.eq_iff]
  have g : a ∉ w.active := fun m => (mem_image.mp m).elim fun i e => h ⟨i,e.2⟩
  simp only [used,mem_filter,miss h,blank,g];simp

theorem listed_eq (t : Function.Injective w.plan.ord) :
    listed (arrays w).value = w.publicNames := by
  ext a
  by_cases h : ∃ i, w.plan.ord i = a
  · obtain ⟨i,rfl⟩ := h
    simp [listed,hit t,filled,Zone.publicNames,t.eq_iff]
  have g : a ∉ w.publicNames := fun m => (mem_image.mp m).elim fun i e => h ⟨i,e.2⟩
  simp only [listed,mem_filter,miss h,blank,g];simp

end Boot

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
