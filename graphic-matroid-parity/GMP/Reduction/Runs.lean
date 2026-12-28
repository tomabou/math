import GMP.Reduction.Radix

/-!
# Stable sorting followed by a single adjacent-run scan

The output keeps the original label of the first item in each run.
The scan inspects every item exactly once, including a skipped duplicate.
-/

namespace GMP.Reduction

variable {α κ : Type*} [LinearOrder α] [LinearOrder κ] {n : ℕ}

/-- An increasing key, with the original identifier as the final tie break. -/
def Earlier (key : α → κ) (x y : α) := key x < key y ∨ key x = key y ∧ x < y

theorem Earlier.le {key : α → κ} {x y : α} (h : Earlier key x y) : key x ≤ key y :=
  h.elim le_of_lt (fun e => e.1.le)

theorem prepend {key : α → κ} {xs : List α} (digit : α → Fin n)
    (h : xs.Pairwise (Earlier key)) :
    (Radix.pass digit xs).val.Pairwise (Earlier (fun p => toLex (digit p,key p))) := by
  apply (Radix.pass_order digit h).imp
  intro x y rel
  rcases rel with lt | ⟨eq,lt|⟨same,lt⟩⟩
  · exact Or.inl (Prod.Lex.lt_iff.mpr (Or.inl lt))
  · exact Or.inl (Prod.Lex.lt_iff.mpr (Or.inr ⟨eq,lt⟩))
  · exact Or.inr ⟨congrArg toLex (Prod.ext eq same),lt⟩

namespace Runs

variable (key : α → κ)

/-- Keep x while deleting subsequent equal keys. -/
def run (x : α) : List α → Counted (List α)
  | [] => ⟨[x],1⟩
  | y :: ys =>
    if key x = key y then
      let t := run x ys
      ⟨t.val,t.clock+1⟩
    else
      let t := run y ys
      ⟨x :: t.val,t.clock+1⟩

def heads : List α → Counted (List α)
  | [] => ⟨[],0⟩
  | x :: xs => run key x xs

omit [LinearOrder α] in
theorem run_size (x : α) (xs : List α) :
    (run key x xs).clock = xs.length+1 ∧ (run key x xs).val.length ≤ xs.length+1 := by
  induction xs generalizing x with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons y ys ih =>
    rw [run]
    split
    · exact ⟨congrArg Nat.succ (ih x).1,Nat.le_succ_of_le (ih x).2⟩
    · exact ⟨congrArg Nat.succ (ih y).1,Nat.succ_le_succ (ih y).2⟩

omit [LinearOrder α] in
theorem size (xs : List α) :
    (heads key xs).clock = xs.length ∧ (heads key xs).val.length ≤ xs.length := by
  cases xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs => exact run_size key x xs

def Minimal (q : α) (xs : List α) := q ∈ xs ∧ ∀ p ∈ xs, key p = key q → q ≤ p

omit [LinearOrder κ] in
private theorem skip {x y : α} {ys : List α} (eq : key x = key y) (lt : x < y) (q : α) :
    Minimal key q (x :: ys) ↔ Minimal key q (x :: y :: ys) := by
  constructor
  · rintro ⟨mem,least⟩
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp mem with rfl | m
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    · intro p hp h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact least _ List.mem_cons_self h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (least _ List.mem_cons_self (eq.trans h)).trans lt.le
      exact least _ (List.mem_cons_of_mem _ hp) h
  · rintro ⟨mem,least⟩
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp mem with rfl | m
      · exact List.mem_cons_self
      rcases List.mem_cons.mp m with rfl | mh
      · exact (lt.not_ge (least _ List.mem_cons_self eq)).elim
      exact List.mem_cons_of_mem _ mh
    · intro p hp h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact least _ List.mem_cons_self h
      exact least _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) h

private theorem emit_first {x : α} {ys : List α}
    (less : ∀ y ∈ ys, key x < key y) (q : α) :
    (q = x ∨ Minimal key q ys) ↔ Minimal key q (x :: ys) := by
  constructor
  · rintro (rfl | ⟨mem,least⟩)
    · refine ⟨List.mem_cons_self,?_⟩
      intro p hp eq
      rcases List.mem_cons.mp hp with rfl | h
      · exact le_rfl
      exact ((less _ h).ne eq.symm).elim
    · refine ⟨List.mem_cons_of_mem _ mem,?_⟩
      intro p hp eq
      rcases List.mem_cons.mp hp with rfl | h
      · exact ((less _ mem).ne eq).elim
      exact least _ h eq
  · rintro ⟨mem,least⟩
    exact (List.mem_cons.mp mem).imp_right fun m =>
      ⟨m,fun p hp => least p (List.mem_cons_of_mem _ hp)⟩

theorem run_mem (q x : α) (xs : List α) (h : (x :: xs).Pairwise (Earlier key)) :
    q ∈ (run key x xs).val ↔ Minimal key q (x :: xs) := by
  induction xs generalizing x with
  | nil => simp [Minimal,run]; rintro rfl _; exact le_rfl
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    have xy := first y List.mem_cons_self
    rw [run]
    split
    · next eq =>
      have lt := (xy.resolve_left (not_lt.mpr eq.ge)).2
      have h' : (x :: ys).Pairwise (Earlier key) :=
        List.pairwise_cons.mpr ⟨fun _ hp => first _ (List.mem_cons_of_mem _ hp),
          (List.pairwise_cons.mp rest).2⟩
      exact (ih x h').trans (skip key eq lt q)
    · next ne =>
      have lt := lt_of_le_of_ne xy.le ne
      have less : ∀ z ∈ y :: ys, key x < key z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact lt
        exact lt.trans_le ((List.pairwise_cons.mp rest).1 _ mem).le
      dsimp only
      rw [List.mem_cons,ih y rest]
      exact emit_first key less q

theorem mem (q : α) {xs : List α} (h : xs.Pairwise (Earlier key)) :
    q ∈ (heads key xs).val ↔ Minimal key q xs := by
  cases xs with
  | nil => simp [Minimal,heads]
  | cons x xs => exact run_mem key q x xs h

end Runs
end GMP.Reduction
