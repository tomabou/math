import FastLDMI.Parcel.Grid
import FastLDMI.External.Index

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
  {l : List V} {R : Fin m → W} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K}  {x y : ℤ}

/-- The size bound is M². The second parameter counts the external rows,
up to a factor three. The first covers the target columns and is ≥ M. -/
structure Shape (M a m : ℕ) : Prop where
  side : 1 ≤ M
  front : M ≤ a
  back : a ≤ M^2
  lo : 1 ≤ m
  hi : m ≤ M^2

def width (M a m : ℕ) := max 1 (min a m / M)

namespace Shape
variable {M : ℕ} (f : Shape M a m)
include f

theorem count : 1 ≤ min a m := le_min (f.side.trans f.front) f.lo

theorem upper : min a m ≤ M^2 := (min_le_left ..).trans f.back

theorem floorBound : min a m / M ≤ M :=
  (Nat.div_le_div_right f.upper).trans (by rw [sq,Nat.mul_div_cancel _ f.side])

theorem cap : width M a m ≤ M := max_le f.side f.floorBound

theorem dim : width M a m ^ 2 ≤ min a m := by
  unfold width
  rcases max_choice 1 (min a m / M) with p|p
  · rw [p,one_pow];exact f.count
  rw [p,sq]
  exact (Nat.mul_le_mul_left _ f.floorBound).trans (Nat.div_mul_le_self _ _)

theorem mask : a*m ≤ M^2*min a m := by
  rw [← min_mul_max]
  rw [mul_comm (min a m)]
  exact Nat.mul_le_mul_right _ (max_le f.back f.hi)

theorem volume : a*m ≤ 2*M^2*M*width M a m := by
  have w := f.mask
  have v : min a m ≤ 2*M*width M a m := by
    have y := Nat.lt_mul_div_succ (min a m) f.side
    have h := Nat.mul_le_mul_left M
      (show min a m / M + 1 ≤ 2*width M a m by unfold width;omega)
    nlinarith
  exact w.trans ((Nat.mul_le_mul_left _ v).trans_eq (by ring))

theorem rate : m*width M a m*M ≤ M^2*min a m := by
  unfold width
  rcases max_choice 1 (min a m / M) with p|p
  · rw [p,mul_one]
    exact (Nat.mul_le_mul_left m f.front).trans ((mul_comm _ _).le.trans f.mask)
  rw [p,mul_assoc]
  exact Nat.mul_le_mul f.hi (Nat.div_mul_le_self _ _)
end Shape

def choose (M a m : ℕ) := do
  let j ← low a m
  let t ← greatest (k:=M) fun i => do
    let y ← External.scale M i.val
    le y j
  let b ← lt t.val 1
  test b (fun _ => ref 1) (fun _ => ref t.val)

theorem choose_val {M : ℕ} (f : Shape M a m) : (choose M a m).val = width M a m := by
  have h (i : Fin (M+1)) : ((do
      let y ← External.scale M i.val
      le y (min a m)) : Pulse Bool).val ↔
      i ≤ (⟨min a m / M,Nat.lt_succ_of_le f.floorBound⟩ : Fin (M+1)) := by
    simp only [bind_val,External.scale_val,Pulse.le,decide_eq_true_eq,Fin.le_def,
      Nat.le_div_iff_mul_le f.side,mul_comm M]
  simp only [choose,bind_val,low,greatest_val h,test_val,Pulse.lt,ref_val,
    decide_eq_true_eq,width]
  split <;> omega

theorem choose_le {M : ℕ} (a m : ℕ) : (choose M a m).time ≤ 40+M*(10*M+45) := by
  have p := greatest_le (k:=M) (p:=fun i => do
    let y ← External.scale M i.val
    le y (min a m)) (n:=10*M+5) (fun i => by
      simp only [bind_time,External.scale_le,Pulse.le];omega) (r:=M) Nat.lt_two_pow_self
  rw [show 10*M+5+40 = 10*M+45 by omega] at p
  simp only [choose,bind_time,low,Pulse.lt,ref_time,test_time,ite_self]
  omega


end
end FastLDMI.Parcel
