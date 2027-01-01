import FastLDMI.Execution.Wires.Align

/-! # Uniqueness of the partition at the upper operations -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

open CallTree

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
    {q : ProgramList b} {w : List Piece}

theorem split_price {a r c s : ProgramList b}
    (pos : ∀ x ∈ a ++ r, 0 < x.ticks) (e : a ++ r = c ++ s)
    (t : time a = time c) : a = c ∧ r = s := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,e⟩
    | cons z zs =>
      have h := pos z (by rw [e]; simp)
      rw [time,time,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at t
      omega
  | cons x xs ih =>
    cases c with
    | nil =>
      have h := pos x (by simp)
      rw [time,time,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons] at t
      omega
    | cons z zs =>
      rw [List.cons_append,List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      have h : ∀ u ∈ xs ++ r, 0 < u.ticks := fun u hu =>
        pos u (List.mem_cons_of_mem x hu)
      rw [time,time,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at t
      obtain ⟨rfl,k⟩ := ih h e (Nat.add_left_cancel t)
      exact ⟨rfl,k⟩

/-- The price sequence and concatenated instructions determine every
cut, even when consecutive occurrences have identical operands. -/
theorem same_cuts {u v : List (ProgramList b)}
    (pos : ∀ x ∈ u.flatten, 0 < x.ticks)
    (e : u.flatten = v.flatten) (t : u.map time = v.map time) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => simp at t
  | cons x xs ih =>
    cases v with
    | nil => simp at t
    | cons z zs =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at t
      rw [List.flatten_cons,List.flatten_cons] at e
      rw [List.flatten_cons] at pos
      obtain ⟨rfl,r⟩ := split_price pos e t.1
      exact congrArg (List.cons x) (ih (fun u h => pos u (List.mem_append_right _ h)) r t.2)

def Partition (w : List Piece) (q : ProgramList b) (u : List (ProgramList b)) :=
  List.Forall₂ (Slice b) w u ∧ q = u.flatten ∧ u.map time = w.map Piece.ticks

theorem Aligned.unique (h : Aligned b w q) (a : Listing.Invoice w q) :
    ∃! u, Partition w q u := by
  obtain ⟨u,r,e,_,k,_⟩ := h.parts
  refine ⟨u,⟨r,e,k⟩,?_⟩
  rintro v ⟨_,g,t⟩
  exact same_cuts (g ▸ a.positive) (g.symm.trans e) (t.trans k.symm)

end
end FastLDMI.Wires
