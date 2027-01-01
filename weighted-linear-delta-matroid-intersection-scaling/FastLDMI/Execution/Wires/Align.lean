import FastLDMI.Execution.Wires.Slice

/-! # Joining the two execution levels without changing order or multiplicity -/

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
    {j : Job} {l : List Token} {z : Listing.Label i}
    {e : Boundary.Op m i K} {v : Boundary.Stream m i K} {q : ProgramList b}
    {w : List Piece}

theorem separate {xs : List (ProgramList b)} (h : Boundary.Replay p w v)
    (a : List.Forall₂ (Block b) v xs) :
    ∃ ls, List.Forall₂ (Slice b) w ls ∧ xs.flatten = ls.flatten := by
  induction h generalizing xs with
  | nil =>
    cases a
    exact ⟨[],.nil,rfl⟩
  | @cons e l s t f _ ih =>
    obtain ⟨u,r,rfl,i,j⟩ := cut a
    obtain ⟨v,d,g⟩ := ih j
    refine ⟨u.flatten::v,.cons ⟨s,Locals.frame_iff.mpr f,u,i,rfl⟩ d,?_⟩
    rw [List.flatten_append,g,List.flatten_cons]

theorem assemble {ls : List (ProgramList b)} (h : List.Forall₂ (Slice b) w ls) :
    Drives b w ls.flatten := by
  induction h with
  | nil => exact ⟨[],.nil,[],.nil,rfl⟩
  | cons d _ ih =>
    obtain ⟨s,f,xs,u,rfl⟩ := d
    obtain ⟨t,k,ys,v,g⟩ := ih
    exact ⟨s ++ t,.cons (Locals.frame_iff.mp f) k,xs ++ ys,concat u v,
      by rw [List.flatten_cons,List.flatten_append,g]⟩

structure Aligned (b : Book p) (w : List Piece) (q : ProgramList b) : Prop where
  detailed : Detailed b w q
  parts : ∃ ls, List.Forall₂ (Slice b) w ls ∧ q = ls.flatten ∧
    ls.length = w.length ∧ ls.map time = w.map Piece.ticks ∧
    (ls.map time).sum = duration w

theorem aligned_iff : Aligned b w q ↔ Listing.Executes b w q := by
  constructor
  · intro h
    obtain ⟨ls,a,rfl,_⟩ := h.parts
    exact drives_iff.mp (assemble a)
  · intro h
    refine ⟨detailed_iff.mpr h,?_⟩
    obtain ⟨v,g,xs,a,rfl⟩ := drives_iff.mpr h
    obtain ⟨ls,r,e⟩ := separate g a
    have c := Slice.prices r
    exact ⟨ls,r,e,r.length_eq.symm,c,congrArg List.sum c⟩

end
end FastLDMI.Wires
