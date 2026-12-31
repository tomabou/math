import Rank2.Local.Return
import Rank2.Union.Realize
import Rank2.Reach.Speed

/-! Square numerical work for one enlarged restriction. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
open Elim Code Internal
namespace Square
variable {h t r G N : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Z : Mid m K} {H L : ℕ[X]}

abbrev Full (m : ℕ) := Mat (Line m) (Line m)
abbrev Base (m : ℕ) := Both (Full m) (Point m)

structure Kit (m : ℕ) where
  mul : MM.Product (Line m) (Line m) (Line m)
  elim : Elim.Solve (Line m) (Line m)

structure Good (a : Kit m) (w G : ℕ) : Prop where
  room : 13*(dim m*dim m) ≤ w
  mul : MM.Valid a.mul w (G*dim m)
  elim : Elim.Gauss a.elim w (4*dim m) (G*(4*dim m))

variable {a : Kit m}

theorem Good.area (ha : Good a w G) {n k u : ℕ} (hn : n ≤ dim m) (hk : k ≤ dim m)
    (hu : u ≤ 9) : matCost n k u ≤ w :=
  (Merge.area_bound (size_pos m) (Or.inl ⟨hn,hk⟩) le_rfl hu).trans ha.room

theorem Good.diagonal (ha : Good a w G) (hx : Stage.Bounded g h x) :
    Cost g (Reach.diag m) x (scales x) w (h+2) := by
  refine Cost.weaken (Cost.matrix (w:=2) (fun i j => ?_))
    (ha.area (size_line m) (size_line m) (by decide)) le_rfl
  rw [scales,Matrix.diagonal_apply]
  split
  · exact ((Cost.arg (show Low g h (Point m) x from hx)).get i.1).weaken le_rfl (by omega)
  · exact (Cost.lit g (A:=Point m) x false).weaken (by decide) (by omega)

def shift (a : Kit m) : Code (Base m) (Full m) :=
  let C : Code (Base m) (Full m) := .fst
  let X : Code (Base m) (Full m) := .seq .snd (Reach.diag m)
  let R := Code.call minusM (Merge.ident T _) (.call a.mul C X)
  .call a.mul X (.seq (.seq R a.elim) .snd)

def high (m G u v : ℕ) := prodH (dim m) (G*dim m) u v
def shiftH (m G h : ℕ) := high m G (h+2) (pivotH m G (2+high m G h (h+2)+3))

theorem Good.shift (ha : Good a w G) (hb : Small g h B) (hx : Stage.Bounded g h x)
    (hr : regular B (scales x)) :
    Cost g (Square.shift a) (B,x) (res B (scales x)) (7*w) (shiftH m G h) := by
  have ht := size_line m
  have hc := Cost.fst (g:=g) (h:=h) (B:=Full m) (D:=Point m) (y:=B) hb x
  have hu := (Cost.snd (g:=g) (h:=h) (A:=Full m) (B:=Point m) (y:=x) B hx).seq (ha.diagonal hx)
  have hu' := hu.weaken (show 0+w ≤ w by omega) (show max h (h+2) ≤ h+2 by omega)
  have hi := Merge.identity (I:=T) (A:=Base m) g (B,x)
  have hm := hi.matSub (hc.matMul hu' ha.mul ht ht ht)
  have hp := Merge.inverse hm ha.elim ht hr
  have hh := hu'.matMul hp ha.mul ht ht ht
  refine hh.weaken ?_ le_rfl
  unfold Cost.plusW
  have := ha.area ht ht (le_refl 9)
  have := ha.area ht ht (by decide : 1 ≤ 9)
  omega
end Square
end Rank2.Local
