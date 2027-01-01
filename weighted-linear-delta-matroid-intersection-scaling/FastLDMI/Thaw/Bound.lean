import FastLDMI.Thaw.Block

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

open Batched

def span (a : ℕ) := (a-1).sqrt+1

theorem span_le (y : 0 < a) (p : a ≤ M^2) : span a ≤ M :=
  Nat.sqrt_lt'.mpr (by omega)

theorem span_size (a : ℕ) : a ≤ span a ^ 2 := by
  have t := Nat.lt_succ_sqrt' (a-1)
  rw [Nat.succ_eq_add_one] at t
  unfold span
  omega

theorem span_cap (y : 0 < a) : span a ^ 2 ≤ 4*a := by
  have b := Nat.sqrt_le' (a-1)
  have h := Nat.sqrt_le_self (a-1)
  unfold span
  rw [add_sq,mul_one,one_pow]
  omega

theorem product_bound {b₀ : ℕ} (p : 1 ≤ β) (d₀ : 0 < d) (d₁ : d ≤ M)
    (w : d^2 ≤ 4*a) (e : d*t ≤ b₀+d) (h : b₀ ≤ 2*(R*M)) (r : 1 ≤ R) :
    t*(7+(300+β)*(d^2)^2) ≤ 4000*β*R*M^2*a := by
  have z : 1 ≤ (d^2)^2 := one_le_pow₀ (one_le_pow₀ d₀)
  have y : 7+(300+β)*(d^2)^2 ≤ 308*β*(d^2)^2 := by
    nlinarith only [z,Nat.mul_le_mul_right ((d^2)^2) p]
  have m := d₁.trans (Nat.le_mul_of_pos_left _ r)
  have x : t*d ≤ 3*(R*M) := by rw [mul_comm];omega
  have u := Nat.mul_le_mul (Nat.mul_le_mul x d₁) w
  have b : t*(d^2)^2 ≤ 12*R*M^2*a := by linarith only [u]
  apply (Nat.mul_le_mul_left t y).trans
  linarith only [Nat.mul_le_mul_left (308*β) b,Nat.zero_le (β*R*M^2*a)]

theorem narrow (F : Setup T K v v M β R) (y : 0 < C.card) (e : L.length ≤ 2*(R*M))
    (A : Matrix V V K) :
    (applySquare T v (span C.card) C L A).time ≤
      50 + v.len*27 + 50*L.length + 4000*β*R*M^2*C.card := by
  have j : 0 < span C.card := Nat.succ_pos _
  have k := span_le y (F.all C)
  have f := F.fuel.use _ j (Nat.pow_le_pow_left k 2)
  exact (square_le f (span_size _) v L A).trans (Nat.add_le_add_left
    (product_bound F.fuel.pos j k (span_cap y) (groups L j).cost e (by have := F.scale;omega)) _)

end
end FastLDMI.Thaw
