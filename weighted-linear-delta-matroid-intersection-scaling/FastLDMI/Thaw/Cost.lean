import FastLDMI.Thaw.Tape
import FastLDMI.Thaw.Bound

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable [DecidableEq K]

def rate (M β R a z : ℕ) := 6000*β*R^2*M^2*a + 500*M^2*z

theorem chain_budget (F : Setup T K v v M β R) (y : 0 < a) (x : a ≤ M^2)
    (h : z ≤ R*M) :
    6 + (18+(a-1)*60 + 1 + (4 + (10*z+1 + 1 +
    (3+z*(51+42*v.len+2*a*(11+2*(R*M)*26)) + 1 +
    (50+v.len*27+50*(2*z)+4000*β*R*M^2*a))))) ≤ rate M β R a z := by
  have u := F.side
  have r := F.scale
  have b := F.fuel.pos
  have t : 1 ≤ M^2 := one_le_pow₀ u
  have i := Nat.mul_le_mul_left (2*a) (Nat.mul_le_mul h (le_refl (R*M)))
  have j := Nat.mul_le_mul_left (2*a) h
  have n := Nat.mul_le_mul_left z F.base
  have m := Nat.mul_le_mul_left z t
  have p := Nat.mul_le_mul_left a t
  have w := Nat.mul_le_mul_left (M^2) y
  have q := Nat.mul_le_mul_left (M^2*a) (show R ≤ R^2 by rw [sq];exact Nat.le_mul_of_pos_left _ (by omega))
  have v₁ := Nat.mul_le_mul_left (R^2*M^2*a) b
  have v₂ := Nat.mul_le_mul_left (R*M^2*a) b
  have v₃ := Nat.mul_le_mul_left (β*M^2*a) (show R ≤ R^2 by rw [sq];exact Nat.le_mul_of_pos_left _ (by omega))
  have e := Nat.mul_le_mul_left (M^2*a) r
  have z₀ : a-1 ≤ M^2 := by omega
  have p₀ := Nat.mul_le_mul_left (R*a) (show M ≤ M^2 by rw [sq];exact Nat.le_mul_of_pos_left _ (by omega))
  unfold rate
  linarith only [u,r,t,x,j,i,n,m,p,w,q,v₁,v₂,v₃,e,z₀,p₀,F.base,Nat.zero_le (M^2*z)]

end
end FastLDMI.Thaw
