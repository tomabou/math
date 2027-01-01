import FastLDMI.Global.Delivery.Quote

/-! # Combining the costs of both recursive calls -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}

theorem inner_pair (h : 0 < M) (u : m ≤ M^2) (p : 0 < (l++r₀).length) :
    price β γ R S M a m (scope (l++r₀)).card d l +
    price β γ R S M a m (scope (l++r₀)).card d r₀ +
      (80+mass (l++r₀)*40) ≤ inner β γ R S M a (d+1) (l++r₀) := by
  have w : m * (scope (l++r₀)).card ≤ load S M a (l++r₀) :=
    (Nat.mul_le_mul u (scope_len _)).trans (Nat.le_add_right ..)
  have z := one_load h p S a
  have b := low_load h S a (l++r₀)
  have g := Nat.mul_le_mul_left (10*(d+1)) (merged S M a l r₀)
  rw [mul_add] at g
  have f : 80+mass (l++r₀)*40 ≤ tax β γ R*load S M a (l++r₀) := by
    apply le_trans _ (Nat.mul_le_mul_right _ cheap_tax)
    omega
  unfold price inner
  rw [← mul_add]
  refine le_trans (Nat.add_le_add_left f _) ?_
  rw [← mul_add,add_mul 4]
  exact Nat.mul_le_mul_left _ (by omega)

theorem price_ok (h : 0 < M) (q : v.len ≤ M^2) (p : 0 < l.length) :
    8+(4+v.len*(3+mass l*16+4)+1+(inner β γ R S M a d l+1+
      last β γ R S M a m n l)) ≤ price β γ R S M a m n d l := by
  have b := base_load p S M a
  have k : M^2*mass l ≤ load S M a l := Nat.le_add_right ..
  have c := Nat.mul_le_mul_right (mass l) q
  have x := one_load h p S a
  have z : 8+(4+v.len*(3+mass l*16+4)+1+(1+(20+(4+M^2*24)))) ≤
      tax β γ R * load S M a l := by
    apply le_trans _ (Nat.mul_le_mul_right _ cheap_tax)
    nlinarith only [b,k,c,x,q]
  have g : plain M m n (mass l)+stock S M a l ≤ m*n+2*load S M a l := by
    simp only [plain,mul_add,mul_one,load] at b ⊢
    omega
  have u := Nat.mul_le_mul (show bundle β γ R ≤ tax β γ R by unfold tax; omega) g
  unfold price inner last
  have t := Nat.mul_le_mul_left (tax β γ R) (show
      load S M a l + (4+10*d)*load S M a l + (m*n+2*load S M a l) ≤
        m*n + 10*(d+1)*load S M a l by
    rw [add_mul,mul_add 10,add_mul]
    omega)
  rw [mul_add (tax _ _ _) (_+_) _,mul_add (tax _ _ _) (load ..)] at t
  omega

end
end FastLDMI.Global.Delivery
