import FastLDMI.Spool.Main
import FastLDMI.Crossing.Main
import FastLDMI.Shear.Order

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Ridge
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}

def move (b : Bool) (o : Event V K) : Move V K := (o.hub,dir b o)

/-- The adjusted price changes only at the pivot. -/
def dropHub (o : Event V K) (q : V → ℤ) (i : V) :=
  q i - if i = o.hub then 2*o.len else 0

def bottom (r : List (Event V K)) (q : V → ℤ) := r.foldl (fun t e => dropHub e t) q

@[simp] theorem bottom_cons : bottom (o::r) q = bottom r (dropHub o q) := rfl

structure Leg (C : Finset V) (q : V → ℤ) (o : Event V K) (x y : ℤ) : Prop where
  legal : Legal C o
  bounds : ∀ i, i ≠ o.hub → o.row i ≠ 0 → x ≤ q i ∧ q i ≤ y

inductive Stack (C : Finset V) : List (Event V K) → (V → ℤ) → (ℤ → ℕ) → Prop
  | nil (q) : Stack C [] q (fun _ => 0)
  | cons {r q o x y f} (step : Leg C q o x y)
      (tail : Stack C r (dropHub o q) f) :
      Stack C (o::r) q (fun p => bill x y p + f p)

theorem Leg.down (t : Leg C q o x y) (h : Chain C Z q g) :
    Chain C (move false o::Z) (dropHub o q) (fun p => bill x y p + g p) := by
  refine .cons h (fun i e => ?_) (fun _ j => t.legal.zero _ j) (fun i e => ?_)
  · change i ≠ o.hub at e
    simp [dropHub,e]
  by_cases u : i = o.hub
  · simp [move,u] at e
  simp [move,dir,u] at e
  simpa [dropHub,u] using t.bounds i u e

theorem Leg.up (t : Leg C q o x y) (h : Chain C Z (dropHub o q) g) :
    Chain C (move true o::Z) q (fun p => bill x y p + g p) := by
  refine .cons h (fun i e => ?_) (fun _ j => t.legal.zero _ j) (fun i e => ?_)
  · change i ≠ o.hub at e
    simp [dropHub,e]
  by_cases u : i = o.hub
  · simp [move,u] at e
  simp [move,dir,u] at e
  exact t.bounds i u e

theorem Stack.up (e : Stack C r q f) : Chain C (r.map (move true)) q f := by
  induction e with
  | nil => exact .nil _
  | cons t _ ih => exact t.up ih

theorem Stack.follow (e : Stack C r q f) (h : Chain C Z q g) :
    Chain C (r.reverse.map (move false) ++ Z) (bottom r q) (fun p => f p + g p) := by
  induction e generalizing Z g with
  | nil => simpa [bottom] using h
  | cons t _ ih =>
    simpa [add_assoc,add_comm,add_left_comm] using ih (t.down h)

theorem Stack.down (e : Stack C r q f) :
    Chain C (r.reverse.map (move false)) (bottom r q) f := by
  simpa using e.follow (.nil _)

theorem Stack.ok (e : Stack C r q f) : ListOK C r := by
  induction e with
  | nil => exact fun _ z => False.elim (List.not_mem_nil z)
  | cons t _ ih =>
    intro i z
    obtain h | h := List.mem_cons.mp z
    · subst i; exact t.legal
    exact ih i h

end
end FastLDMI.Ridge
