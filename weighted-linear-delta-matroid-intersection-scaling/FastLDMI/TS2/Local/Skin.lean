import FastLDMI.TS2.Local.Bounds

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Local

open Compress Projection Recursive Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C M : ℕ} {s : Slots V} {h x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f : V → K} {R : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k : Fin m} {Y : Record (Fin m) K} {d : Axis V}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}
    {mix : Fin n → Fin l → K} {P : Strip.Rig (Fin m) (Labels m)}
    {u : Select.Worker m K} {permit : (Fin m → ℕ) → Prop}

variable {mode : Bool} {o : Desk K} {E : ℕ} {z : Chip.Layout V K n}

inductive Change (V K : Type) (n : ℕ) where
  | vacant
  | some (z : Chip.Layout V K n) (π : V → Fin z.l) (p : Patch V K z.l)

structure Alter (s : Slots V) (h x : V) (w : V → ℕ)
    (B : Matrix V V K) (f : V → K)
    (z : Chip.Layout V K n) (π : V → Fin z.l) (p : Patch V K z.l) : Prop where
  ready : p.Ready s h x w B f z.core
  inverse : Function.LeftInverse π z.core
  side : Chip.Dense s h z.outer
  span : z.l ≤ 2*z.m+2
  first : 0 < z.m
  live : 0 < z.l

def Answer (s : Slots V) (h x : V) (w : V → ℕ)
    (B : Matrix V V K) (f : V → K) (y : Change V K n) :=
  ∃ z π p, y = .some z π p ∧ Alter s h x w B f z π p

def pack (z : Chip.Layout V K n) (π : V → Fin z.l) (p : Patch V K z.l) := do
  let _ ← ref z
  let _ ← ref π
  let _ ← ref p
  ref (Change.some z π p)

theorem pack_time (z : Chip.Layout V K n) (π : V → Fin z.l) (p : Patch V K z.l) :
    (pack z π p).time = 7 := rfl

def elaborate (o : Desk K) (d : Axis V) (α : V ≃ Fin n)
    (s : Slots V) (x : V) (get : Chip.Read V K) (f : V → K) (w : V → ℕ)
    (z : Chip.Layout V K n) (k : Fin z.l) := do
  let e ← ref z.core
  let ρ ← ref z.keep
  let q ← ref z.mix
  let π ← position d (Strip.fin z.l) e k
  let p ← body o d α s x get f w e ρ q π
  pack z π p

end Local

end
end FastLDMI.TS2
