import FastLDMI.Global.Finder.Scale
import FastLDMI.Global.Finder.Choose

/-! # Metered scatter at bucket L with overlap debt -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
noncomputable section

namespace Inventory
variable 
    {M R L a n x y f h c : ℕ}

variable {m b k t e r : ℕ}
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W]
open Shear Pulse 
variable {C : Finset V} {B : Matrix V W K}
  {β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {q : V → ℤ} {bills : ℤ → ℕ}
  {P : List (Shear.Term V W K)} {s : List (List V)}
variable [DecidableEq K]

structure Frame (T : MM.Seed) (K : Type) [Field K] (v : Axis V) (w : Axis W) (C : Finset V)
    (M L a n m β R : ℕ) : Prop where
  box : Box M L n m
  base : v.len ≤ M^2
  cols : C.card = n
  size : n ≤ a
  rows : w.len ≤ 3*m
  fuel : Parcel.Supply T K (M^2) β
  bits : v.len.log2+1 ≤ R

namespace Frame
variable (F : Frame T K v w C M L a n m β R)
include F

theorem engine : Parcel.Engine T K (stripe M L n m ^ 2) (stripe M L n m) β :=
  F.fuel.use _ (le_max_left 1 _) (F.box.dim.trans F.box.area)

theorem ready_size (z : Parcel.Ready q C (stripe M L n m^2) s) :
    stripe M L n m ^ 2 * s.length ≤ 2*n := by
  have u := F.box.dim.trans (min_le_left ..)
  have t := z.count
  rw [F.cols] at t
  omega

theorem effort (z : Parcel.Ready q C (stripe M L n m^2) s)
    (t : P.length ≤ R*(M*L)) (p : Parcel.Spread q P bills) (h : ∀ i, bills i ≤ R+e)
    (B : Matrix V W K) :
    (50+M*(10*M+55))+1+(16+1+
      (60+v.len*27+110*(v.len.log2+1)*C.card+50*C.card+1+
        (Parcel.grid T w (stripe M L n m) (stripe M L n m^2) P s B).time)) ≤
      20000*β*allowance M L a n m R P.length e := by
  have r := F.box.dim.trans (min_le_right ..)
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Parcel.grid_le F.engine z.width F.fuel.pos r F.rows P B) _) _) _).trans ?_
  rw [z.index.length,F.cols]
  exact F.box.total (F.ready_size z) F.size t (by have := F.bits; omega)
    (Parcel.charge_le p z.order h) F.fuel.pos F.base F.bits

end Frame

def scatter (T : MM.Seed) (v : Axis V) (w : Axis W) (C : Finset V) (M L n m : ℕ)
    (q : V → ℤ) (P : List (Shear.Term V W K)) (B : Matrix V W K) := do
  let d ← choose M L n m
  let z ← External.sq d
  let s ← Parcel.plan v C q z
  Parcel.grid T w d z P s B

end Inventory

end
end FastLDMI.Global.Finder
