import FastLDMI.Gate.Recursive.Frame

/-! # Change only the derivations at command nodes in a history-producing run -/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

open Gate.Route (Widen edit Extends)

variable (u : Widen (Raw.machine q) (Raw.machine (edit q p)).op)

include u in
theorem reports : Extends (Raw.report q) (Raw.report (edit q p)) where
  first := by
    rintro x z t ⟨k,e,b,c⟩
    exact ⟨k,u.invoke (C:=Raw.storage (Logger.room i) q) (k:=Logger.room i)
      (s:=.first x) (y:=z.1) (t:=k) e,b,c⟩
  next := by
    rintro x z t ⟨k,e,b,c⟩
    exact ⟨k,u.invoke (C:=Raw.storage (Logger.room i) q) (k:=Logger.room i)
      (s:=.next (x.1,x.2.1)) (y:=z.1) (t:=k) e,b,c⟩

def shift : Event q → Event (edit q p)
  | .unit o => .unit o
  | .first a d => .first a (u.child d)
  | .next a d => .next a (u.child d)

theorem shift_block (v : Event q) :
    block (shift u v) = (reports u).block (block v) := by
  cases v <;> simp only [shift,block,Extends.block]
  · congr 1
    exact congrArg Logger.firstClock (u.time _)
  · congr 1
    exact congrArg (fun k => Logger.nextClock k _) (u.time _)

theorem shift_atoms (v : Event q) :
    inputs (shift u v) = (inputs v).map u.leaf := by
  cases v with
  | unit => rfl
  | first _ c => exact u.child_log c
  | next _ c => exact u.child_log c

theorem shift_record (a : Atom q) :
    record (p:=edit q p) (u.leaf a) = record (p:=q) a := by
  cases a with
  | engine i => cases i <;> rfl
  | entry e => cases e <;> rfl
  | _ => rfl

theorem shift_bill (l : Tape q) :
    billed (l.map (shift u)) = billed l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [billed,List.map_cons,List.flatMap_cons,List.map_append,shift_atoms u,
      List.map_map,Function.comp_def,shift_record u] at ih ⊢
    rw [ih]

theorem shift_spine (l : Tape q) :
    spine (l.map (shift u)) = (spine l).map (reports u).block := by
  simp only [spine,List.map_map,Function.comp_def,shift_block u]

theorem shift_walk {l : Tape q} (e : walk q j s l) :
    walk (edit q p) j s (l.map (shift u)) := by
  rw [walk,shift_spine]
  exact (reports u).run e

theorem shift_cost (l : Tape q) :
    sumCost (chainLog (edit q p) j s (l.map (shift u))) = sumCost (chainLog q j s l) := by
  rw [chain_time,chain_time,body_time,body_time,shift_spine]
  have a : Scaling.DigitSteps.Block.cost ∘ (reports u).block =
      Scaling.DigitSteps.Block.cost := by
    funext v
    cases v <;> rfl
  rw [Scaling.DigitSteps.ticks,List.map_map,a]
  rfl

end
end FastLDMI.Gate.Recursive
