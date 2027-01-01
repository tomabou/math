import FastLDMI.TS2.Refill.Witness
import FastLDMI.TS2.Buckets.Rank

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Sparse

open Compress Projection Refill
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)} {d : Axis V}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}

/-- The sparse change sent to the arm and support propagation routines.
Outside the marked labels an unchanged unit column and an old choice
are implicit. -/
structure Patch (V K : Type) (m : ℕ) where
  active : Finset V
  add : Matrix V (Fin m) K
  part : V → Finset (Fin m)
  priority : V → ℕ

namespace Patch
variable {Z : Patch V K m}

def support (e : Fin m → V) (Z : Patch V K m) (i : V) :=
  if i ∈ Z.active then (Z.part i).image e else insert i ((Z.part i).image e)

def row (e : Fin m → V) (Z : Patch V K m) (i : V) :=
  if i ∈ Z.active then lift e (Z.add i) else Star.unitVec K i + lift e (Z.add i)

def result (e : Fin m → V) (Z : Patch V K m) (x : V) : Record V K where
  indices := univ.erase x
  pick := support e Z
  vector := Matrix.of (row e Z)
  height := Z.priority

structure Valid (s : Slots V) (h x : V) (w : V → ℕ) (B : Matrix V V K)
    (f : V → K) (e : Fin m → V) (Z : Patch V K m) : Prop where
  core : univ.image e = Z.active
  inj : Function.Injective e
  rim : Rim s h ⊆ Z.active
  hit : x ∈ Z.active
  only : ∀ i ∉ Z.active, ∀ j, Z.add i j ≠ 0 → e j ∈ Rim s h
  side : ∀ i ∉ Z.active, ∀ j ∈ Z.part i, s.hub (e j) ≠ h
  done : Optimal s w B f univ x (result e Z x)

structure Ready (s : Slots V) (h x : V) (w : V → ℕ) (B : Matrix V V K)
    (f : V → K) (e : Fin m → V) (Z : Patch V K m) : Prop extends Valid s h x w B f e Z where
  ranks : Priority (univ.erase x) (Compress.score s.height ∘ support e Z) Z.priority
  ordered : w = s.height → Glue.Weighted x s B f (result e Z x)

end Patch

end Sparse

end
end FastLDMI.TS2
