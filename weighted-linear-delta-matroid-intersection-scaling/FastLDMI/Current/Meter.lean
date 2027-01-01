import FastLDMI.Sift.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Current
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Sift
variable {T : MM.Seed} {R β c b₀ y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}


def price (β R : ℕ) := 100000*β*R*R
def fund (M a m : ℕ) := M^2*(1 + min a m)
def quota (M a m t : ℕ) : List (Event V K) → ℕ
  | [] => 3*fund M a m
  | h :: r => 2*fund M a m + M^2*(h::r).length + t

def stepFee (β R z : ℕ) := 20*price β R*z

structure Layout (T : MM.Seed) (K : Type) [Field K] (v : Axis V) (w : Axis W) (E : Finset V)
    (M a m β R : ℕ) : Prop extends Parcel.Frame T K v w E M a m β R where
  size : E.card = a
  large : 2 ≤ M
  log : 6 ≤ R

namespace Layout
variable (F : Layout T K v w E M a m β R)
include F

theorem square : 1 ≤ M^2 := one_le_pow₀ F.shape.side

theorem fixed : 1 ≤ a := F.shape.side.trans F.shape.front

theorem cube : a ≤ M^3 := F.shape.back.trans (pow_le_pow_right₀ F.shape.side (by decide))

theorem multiplier : 100000 ≤ price β R := by
  have l : 1 ≤ R := by have := F.log;omega
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ F.fuel.pos)
    ((Nat.le_mul_of_pos_right _ l).trans (Nat.le_mul_of_pos_right _ l))

theorem work (h : G.card ≤ a) : G.card * w.len ≤ 3*fund M a m := by
  have b := Nat.mul_le_mul h (F.rows.trans (Nat.mul_le_mul_left 3 F.shape.hi))
  have c := Nat.mul_le_mul (h.trans F.shape.back) F.rows
  unfold fund; rw [mul_add,mul_one]
  rcases le_total a m with p|p
  · rw [min_eq_left p]; linarith only [b,Nat.zero_le (M^2)]
  rw [min_eq_right p]; linarith only [c,Nat.zero_le (M^2)]

theorem rows_le (d : M^2 * G.card ≤ c) : G.card * w.len ≤ 3*c := by
  have b := Nat.mul_le_mul_left G.card (F.rows.trans (Nat.mul_le_mul_left 3 F.shape.hi))
  linarith only [b,d]

theorem clear_cost (r : List (Event V K)) (t : ℕ) :
    Ridge.fee M a m β R (2*t/M^3) r.length ≤
      price β R * (2*fund M a m + M^2*r.length + t) := by
  have x : 0 < R := by have := F.log;omega
  have h₀ := Nat.div_mul_le_self (2*t) (M^3)
  have e : Parcel.allowance M a m r.length R (2*t/M^3) ≤
      2*R * (2*fund M a m + M^2*r.length + t) := by
    unfold Parcel.allowance fund
    have d := Nat.le_mul_of_pos_left (M^2*(1+r.length)+2*t) x
    linarith only [h₀,d,Nat.zero_le (R*M^2),Nat.zero_le (R*M^2*min a m),Nat.zero_le (R*M^2*r.length)]
  have e' := Nat.mul_le_mul_left (23000*β*R) e
  unfold Ridge.fee price
  linarith only [e',Nat.zero_le (β*R*R*(2*fund M a m + M^2*r.length + t))]
end Layout


end
end FastLDMI.Current
