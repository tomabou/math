import FastLDMI.Global.Grid.Route

/-! # Linear scan for a crossing edge -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Spans
open Numeric Numeric.Entry Distance Arbor Pulse
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B : Numeric.Tree T W} {e f r u v w : W} {D : MatrixD (Axes T I) W}
  {seen : W → Bool} {n : ℕ} {S : Initial T W I K}

def candidate (B : Numeric.Tree T W) (seen : W → Bool) (e : W) := do
  let ok ← bit B.edges e
  let u ← Pulse.read B.src e
  let v ← Pulse.read B.dst e
  let s ← Pulse.read seen u
  let t ← Pulse.read seen v
  test ok (fun _ => Pulse.xor s t) (fun _ => ref false)

def first (a : Axis W) (B : Numeric.Tree T W) (seen : W → Bool) := do
  let m ← mask a (candidate B seen)
  let l ← Pulse.collect a m
  Pulse.head l

theorem candidate_val (B : Numeric.Tree T W) (seen : W → Bool) (e : W) :
    (candidate B seen e).val = true ↔ frontier B seen e := by
  by_cases h : e ∈ B.edges <;>
    simp [candidate,frontier,bit,Pulse.read,test_val,Pulse.xor,h]

theorem candidate_time (B : Numeric.Tree T W) (seen : W → Bool) (e : W) :
    (candidate B seen e).time ≤ 25 := by
  simp only [candidate,bind_time,bind_val,Pulse.read,bit,test_time,Pulse.xor,ref_time]
  split <;> decide

theorem first_le (a : Axis W) (B : Numeric.Tree T W) (seen : W → Bool) :
    (first a B seen).time ≤ 13+a.len*56 := by
  have x := mask_le a (candidate_time B seen)
  have y := Pulse.collect_le a (mask a (candidate B seen)).val
  simp only [first,bind_time,bind_val,Pulse.head]
  omega

theorem first_spec (a : Axis W) (B : Numeric.Tree T W) (seen : W → Bool) :
    match (first a B seen).val with
    | some e => frontier B seen e
    | none => ∀ e, ¬ frontier B seen e := by
  let d := (mask a (candidate B seen)).val
  have x : ∀ e, e ∈ (Pulse.collect a d).val ↔ frontier B seen e := by
    intro e
    simp [Pulse.collect_val,d,a.contains,mask_val,Axis.mem_bits,candidate_val]
  change match (Pulse.collect a d).val.head? with
    | some e => frontier B seen e
    | none => ∀ e, ¬ frontier B seen e
  generalize (Pulse.collect a d).val = l at x ⊢
  cases l with
  | nil =>
    intro e t
    exact (List.not_mem_nil ((x e).mpr t))
  | cons e l => exact (x e).mp (List.mem_cons_self ..)

end
end FastLDMI.Global.Spans
