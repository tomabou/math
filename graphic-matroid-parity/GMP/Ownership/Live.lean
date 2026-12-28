import GMP.Ownership.Endpoint
import GMP.Ownership.Sound

/-!
# Scope of the two ownership results

Name balance and equality of logs hold for every code tree, without
a layout assumption. The stronger correspondence with nested values
uses an explicit syntactic typing derivation. Its premise contains
no execution facts.
-/

namespace GMP.Execution.Ownership

open Bundle Layout ScalarTrace

variable {F X Y : Type} [Field F] [DecidableEq F]

/-- No existing name can return from the first half of an invoke.
That half starts from a scalar borrow and can allocate fresh buffers. -/
theorem invoked (d : Format F false X) (p : Code F X Y) (x : X) (s : Bank)
    {j : ℕ} (hj : j < s.next) :
    count j (run p x (s.as (clear d))).bank.owners = 0 := by
  have a := (run_good p x (s.as (clear d))).balance.old (j := j) hj
  exact Nat.eq_zero_of_le_zero (a.trans_eq (clear_count _ _))

/-- A live name set aside by frame is absent from the body result. -/
theorem parked (p : Code F X Y) (x : X) (s : Bank) (h : s.Unique)
    {j : ℕ} (live : 0 < count j s.owners.left) :
    count j (run p x s.right).bank.owners = 0 := by
  have c := h j
  have w := split_count j s.owners
  unfold issued at c
  split at c
  · rename_i lt
    have a := (run_good p x s.right).balance.old (j := j) lt
    change _ ≤ count j s.owners.right at a
    omega
  omega

/-- The induction applies at every subprogram boundary with its own
input and output layouts. It also applies at every loop invocation. -/
theorem Typed.preserved {p : Code F X Y} {a : Layout F X} {b : Layout F Y}
    (t : Typed p a b) {x : X} {s : Bank} (ok : a.Fits x s.owners) (h : s.Unique) :
    let z := run p x s
    p.Executes x z.result ∧ b.Fits z.result.1 z.bank.owners ∧ z.bank.Unique ∧
      s.next ≤ z.bank.next ∧ z.bank.next ≤ s.next + z.result.2.length := by
  obtain ⟨e,u,_,lo,hi⟩ := unique p x s h
  exact ⟨(p.executes_iff _ _).mpr e.symm,t.aligned x s ok,u,lo,hi⟩

theorem all_empty {r : Bundle} (h : ∀ i, Blank (row i r)) : Blank r := by
  induction r with
  | empty => exact blank_empty
  | header => exact h 0
  | pair u v _ ih => exact Blank.split.mpr ⟨h 0,ih (fun i => h (i+1))⟩

/-- For the public input and output layouts the mask has exactly one
owner and its Boolean cells have none. This conclusion uses Typed. -/
theorem Typed.mask {p : Code F (ℕ × Array ℕ) (Array Bool)}
    (t : Typed p (.pair .index (.table .index)) (.table .bit)) (n : ℕ) (a : Array ℕ) :
    let z := run p (n,a) initial
    p.Executes (n,a) z.result ∧
      ∃ i r, z.bank.owners = .header i r ∧ Blank r ∧ i < z.bank.next ∧
        ∀ j, count j z.bank.owners = if i = j then 1 else 0 := by
  let z := run p (n,a) initial
  have init : Fits (.pair .index (.table .index) : Layout F _) (n,a) initial.owners := by
    have ha : Fits (Layout.table .index : Layout F _) a (.header 0 .empty) := by
      refine ⟨_,_,rfl,fun i _ => ?_,fun i _ => row_empty i⟩
      rw [row_empty]
      exact blank_empty
    have hn : Fits (Layout.index (F := F)) n .empty := blank_empty
    exact hn.pair ha
  obtain ⟨physical,shape,unique,_,_⟩ := t.preserved init initial_unique
  obtain ⟨i,r,e,rows⟩ := shape
  have clean : Blank r := by
    apply all_empty
    intro j
    by_cases lt : j < z.result.1.size
    · exact rows.cell _ lt
    rw [rows.past _ (Nat.le_of_not_lt lt)]
    exact blank_empty
  have num (j : ℕ) : count j z.bank.owners = if i = j then 1 else 0 := by
    change z.bank.owners = _ at e
    rw [e,count,clean,Nat.add_zero]
  refine ⟨physical,i,r,e,clean,?_,num⟩
  have bound : count i z.bank.owners ≤ issued i z.bank.next := unique i
  rw [num,ite_eq_left rfl,issued] at bound
  split at bound <;> omega

end GMP.Execution.Ownership
