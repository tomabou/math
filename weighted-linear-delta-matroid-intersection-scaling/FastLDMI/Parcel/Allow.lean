import FastLDMI.Parcel.Sort

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}
variable [DecidableEq K]

namespace Frame
variable (F : Frame T K v w C M a m β R)
include F

theorem ready_size (b : Ready q C (width M a m^2) s) :
    width M a m ^ 2 * s.length ≤ 2*a := by
  have i := F.shape.dim.trans (min_le_left ..)
  have j := b.count
  have r := F.cols
  omega

theorem engine : Engine T K (width M a m^2) (width M a m) β :=
  F.fuel.use _ (le_max_left 1 _) (F.shape.dim.trans F.shape.upper)

theorem effort (b : Ready q C (width M a m^2) s) (t : L.length ≤ R*M)
    (e : Spread q L f) (k : ∀ i, f i ≤ R+p) (A : Matrix V W K) :
    (grid T w (width M a m) (width M a m^2) L s A).time ≤
      3+s.length*11+L.length*(s.length*29+C.card*22)+
      20000*β*allowance M a m L.length R p := by
  have r := F.shape.dim.trans (min_le_right ..)
  apply (grid_le F.engine b.width F.fuel.pos r F.rows L A).trans
  rw [b.index.length]
  apply Nat.add_le_add_left
  exact charge_budget F.shape (by have := F.bits; omega) t (F.ready_size b)
    (charge_le e b.order k) F.fuel.pos

theorem room (b p : ℕ) :
    M^2+b*M^2+R*M^2 ≤ β*allowance M a m b R p := by
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ F.fuel.pos)
  unfold allowance
  have u := Nat.le_mul_of_pos_right R F.shape.count
  rw [mul_add,mul_add,mul_add,mul_one]
  linarith only [Nat.mul_le_mul_left (M^2) u,Nat.zero_le (M^2*(M*p))]

theorem book (i : width M a m ^2*t ≤ 2*a) (b p : ℕ) :
    (40+M*(10*M+45))+1+(16+1+
      (60+v.len*27+110*(v.len.log2+1)*C.card+50*C.card+1+
        (3+t*11+b*(t*29+C.card*22)+20000*β*allowance M a m b R p))) ≤
      21000*β*allowance M a m b R p := by
  have d := (Nat.one_le_pow 2 (width M a m) (le_max_left 1 _))
  have y := Nat.le_mul_of_pos_left t d
  have o := F.shape.side
  have u := F.shape.front.trans F.shape.back
  have h := F.cols.trans F.shape.back
  have l := F.base
  have s : t ≤ 2*M^2 := by have := F.shape.back;omega
  have r := Nat.mul_le_mul F.bits h
  have c := Nat.mul_le_mul_left b (show t*29+C.card*22 ≤ 80*M^2 by omega)
  linarith only [o,u,h,l,s,r,c,F.room b p,Nat.zero_le (M^2),
    Nat.zero_le (b*M^2),Nat.zero_le (R*M^2)]

end Frame


end
end FastLDMI.Parcel
