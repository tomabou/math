import FastLDMI.Global.Slate.Plan

/-! # Complete generation of a command in linear time -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


def finalize (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Bed V K) (φ : V → K) (L : ℤ)
    (sons : List V) (f : V → ℕ) (j : V) : List V → Pulse (Plan V W K)
  | [] => do
    let _ ← ref false
    let _ ← Pulse.cons h []
    fromList v ω d C h x φ L [h] 0 sons f j
  | i::l => do
    let _ ← ref true
    fromList v ω d C h x φ L (i::l) ⟨0,Nat.succ_pos _⟩ sons f j

theorem finalize_ok (v : Axis V) (ω : Axis W) (sw : Stock γ d)
    (br : Branch P (inside C) h q M l₀ φ x L)
    (ok : l.Nodup) (tz : l.toFinset = C) :
    (finalize v ω d C h x φ l₀ (collect v (sons C x.m)).val (size C x.m) (hub v C x.m h) l).Ensures
      (Prepared v γ d C h x φ l₀) (104+v.len*5+ω.len*92+C.card*115) := by
  cases l with
  | nil =>
    have w := br.center
    simp [inside,← tz] at w
  | cons i l =>
    rw [finalize]
    apply Ensures.mono (local_read (fromList_ok v ω sw br ok tz ⟨0,Nat.succ_pos _⟩))
    omega

def start (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Bed V K) (φ : V → K) (L : ℤ) := do
  let m ← ref x.m
  let list ← collect v C
  let count ← number v list m
  let sons ← children v C m
  let j ← largest sons count m h
  finalize v ω d C h x φ L sons count j list

theorem span_length (v : Axis V) (t : l.Nodup) : l.length ≤ v.len := by
  rw [← List.toFinset_card_of_nodup t,Axis.length_eq]
  exact card_le_univ _

theorem start_ok (v : Axis V) (ω : Axis W) (sw : Stock γ d)
    (br : Branch P (inside C) h q M l₀ φ x L) :
    (start v ω d C h x φ l₀).Ensures
      (Prepared v γ d C h x φ l₀) (140+v.len*241+ω.len*92) := by
  have a := (collected v C).1
  have b : ((collect v C).val).length ≤ v.len := span_length v a.1
  have y := (collected v (sons C x.m)).1
  have r := span_length v y.1
  have n : (number v (collect v C).val x.m).val = size C x.m := by
    rw [number_val v a.1,a.2]
  unfold start
  apply Ensures.mono
  · apply local_read
    apply after_time (collect_le v C)
    apply Pulse.fixed n (number_time ..)
    apply Pulse.fixed (children_val ..) (children_ok ..).2
    apply Pulse.fixed (x:=hub v C x.m h) rfl (largest_time ..)
    exact finalize_ok v ω sw br a.1 a.2
  have t : C.card ≤ v.len := by rw [Axis.length_eq];exact card_le_univ _
  omega

end
end FastLDMI.Global.Slate
