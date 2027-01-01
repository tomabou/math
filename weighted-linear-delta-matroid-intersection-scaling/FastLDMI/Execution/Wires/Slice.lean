import FastLDMI.Execution.Wires.Segments
import FastLDMI.Execution.Locals.Trace

/-! # Disjoint contiguous pieces of the final instruction list

The split is along the executed list, including singletons and
adjacent identical calls. No search for a segment by value occurs. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

theorem cut {X Y : Type 1} {R : X → Y → Prop} {xs ys : List X} {s : List Y}
    (h : List.Forall₂ R (xs ++ ys) s) :
    ∃ l r, s = l ++ r ∧ List.Forall₂ R xs l ∧ List.Forall₂ R ys r := by
  induction xs generalizing s with
  | nil => exact ⟨[],s,rfl,.nil,h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ y _ _ a t =>
      obtain ⟨l,r,rfl,u,v⟩ := ih t
      exact ⟨y::l,r,rfl,.cons a u,v⟩

theorem concat {X Y : Type 1} {R : X → Y → Prop} {xs ys : List X} {u v : List Y}
    (h : List.Forall₂ R xs u) (k : List.Forall₂ R ys v) :
    List.Forall₂ R (xs ++ ys) (u ++ v) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih

open CallTree

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
    {j : Job} {l : List Token} {z : Listing.Label i}
    {e : Boundary.Op m i K} {v : Boundary.Stream m i K} {q : ProgramList b}
    {w : List Piece}

def Slice (b : Book p) (e : Piece) (s : ProgramList b) : Prop :=
  ∃ v : Boundary.Stream m i K, Locals.Frame p e v ∧
    ∃ xs, List.Forall₂ (Block b) v xs ∧ s = xs.flatten

theorem Slice.clock {a : Piece} (h : Slice b a q) : time q = a.ticks := by
  obtain ⟨v,g,xs,d,rfl⟩ := h
  exact (block_times d).2.trans g.clock

theorem Slice.prices {ls : List (ProgramList b)} (h : List.Forall₂ (Slice b) w ls) :
    ls.map time = w.map Piece.ticks := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons,List.map_cons,a.clock,ih]

end
end FastLDMI.Wires
