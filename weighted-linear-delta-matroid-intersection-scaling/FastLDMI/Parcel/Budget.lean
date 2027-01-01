import FastLDMI.Parcel.Scale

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
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}

structure Frame (T : MM.Seed) (K : Type) [Field K] (v : Axis V) (w : Axis W) (C : Finset V)
    (M a m β R : ℕ) : Prop where
  shape : Shape M a m
  base : v.len ≤ M^2
  cols : C.card ≤ a
  rows : w.len ≤ 3*m
  fuel : Supply T K (M^2) β
  bits : v.len.log2+1 ≤ R

def allowance (M a m b R p : ℕ) := M^2*(b+1+R*min a m+M*p)

theorem dot_budget (u : Shape M a m) (r : 0 < R) (l : b ≤ R*M)
    (e : width M a m ^2*t ≤ 2*a)
    (c : k ≤ b+t*(R+p)) :
    m*width M a m*(k+t*width M a m) ≤ 10*allowance M a m b R p := by
  let d := width M a m
  have w : 1 ≤ d := le_max_left .. 
  have h : m*d*t ≤ 4*M^2*M := by
    apply Nat.le_of_mul_le_mul_right _ w
    change d^2*t ≤ _ at e
    have r := Nat.mul_le_mul_left m e
    have r₀ := u.volume
    change _ ≤ 2*M^2*M*d at r₀
    have v : m*d*t*d ≤ 2*(a*m) := by nlinarith
    have r₁ : m*d*t*d ≤ 4*M^2*M*d := by nlinarith
    exact r₁
  have b₁ : m*d*b ≤ R*(M^2*min a m) := by
    have v := Nat.mul_le_mul_left (m*d) l
    have w := Nat.mul_le_mul_left R u.rate
    change R*(m*d*M) ≤ _ at w
    nlinarith
  have s : m*d*t*d ≤ 2*M^2*min a m := by
    have h := Nat.mul_le_mul_left m e
    change m*(d^2*t) ≤ _ at h
    nlinarith only [h,u.mask]
  have j : m*d*t ≤ 2*M^2*min a m :=
    (Nat.le_mul_of_pos_right _ w).trans s
  unfold allowance
  change m*d*(k+t*d) ≤ _
  nlinarith only [Nat.mul_le_mul_left (m*d) c,b₁,s,Nat.mul_le_mul_left R j,
    Nat.mul_le_mul_right p h,Nat.le_mul_of_pos_left (M^2*min a m) r,
    Nat.zero_le (M^2*(b+1)),Nat.zero_le (M^2*M*p),Nat.zero_le (R*M^2*min a m)]

theorem charge_budget (u : Shape M a m) (r : 0 < R) (l : b ≤ R*M)
    (e : width M a m ^2*t ≤ 2*a)
    (c : k ≤ b+t*(R+p)) (x : 0 < β) :
    1800*β*m*width M a m*(k+t*width M a m) ≤
      20000*β*allowance M a m b R p := by
  have y := Nat.mul_le_mul_left (1800*β) (dot_budget u r l e c)
  nlinarith only [y,Nat.zero_le (β*allowance M a m b R p)]


end
end FastLDMI.Parcel
