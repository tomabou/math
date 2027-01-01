import FastLDMI.Global.Delivery.Prepare

/-! # Constructing the execution bound of each sparse interval product -/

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

structure Config (T : MM.Seed) (K : Type) [Field K] (v : Axis V) (w : Axis W)
    (M m β γ R : ℕ) (S : Finset ℕ) : Prop where
  base : 0 < M
  small : v.len ≤ M^2
  width : w.len ≤ 3*m
  pos : 0 < m
  high : m ≤ M^2
  fuel : Parcel.Supply T K (M^2) β
  budget : 1 ≤ γ
  bits : v.len.log2 + 1 ≤ R
  active : ∀ L ∈ S, 0 < L
  labels : S.card ≤ R

variable (cfg : Config T K v w M m β γ R S)

include cfg in
theorem frame (b : n = C.card) (k : 0 < n) (d : n ≤ a)
    (h : L ∈ S) : Inventory.Frame T K v w C M L a n m β (γ*(R+11)) := by
  have r := (card_le_univ C).trans_eq v.length_eq.symm
  have u : R+11 ≤ γ*(R+11) := Nat.le_mul_of_pos_left _ cfg.budget
  have p := cfg.bits
  exact ⟨⟨cfg.base,cfg.active _ h,k,cfg.pos,b.trans_le (r.trans cfg.small),cfg.high⟩,cfg.small,b.symm,
    d,cfg.width,cfg.fuel,by omega⟩

def factor (β γ R : ℕ) := 50000*β*(γ*(R+11))
def plain (M m n d : ℕ) := M^2*(1+d)+m*n
def rowTime (β γ R M L a m n : ℕ) (l : Pack V K) :=
  factor β γ R * (plain M m n (mass l) + rate M a L * count l L)

theorem subtotal {j t : ℕ} (p : 0 < β) (h : 1 ≤ γ) (z : 0 < M)
    (b : j ≤ t)
    (m a L R w : ℕ) :
    20+(3+t*(97+M^2*14))+20000*β*Inventory.allowance M L a n m (γ*(R+11)) j (γ*w) ≤
      factor β γ R * (plain M m n t + rate M a L * w) := by
  let f := γ*(R+11)
  have u : 1 ≤ f := by have : R+11 ≤ f := Nat.le_mul_of_pos_left _ h; omega
  have v : 1 ≤ M^2 := Nat.one_le_pow _ _ z
  have d := Nat.mul_le_mul_left (β*f) (Nat.mul_le_mul_left (M^2) b)
  have e := Nat.mul_le_mul_left (β*(rate M a L*w))
    (show γ ≤ f from Nat.le_mul_of_pos_right _ (by omega))
  have a₁ := Nat.mul_le_mul_left (M^2*(1+t)) (Nat.mul_pos p u)
  have a₂ := Nat.mul_le_mul_left t v
  unfold Inventory.allowance factor plain
  change _ + 20000*β*(f*(_+_)+_) ≤ 50000*β*f*_
  linarith only [d,e,a₁,a₂,v,Nat.zero_le (β*f*(m*n)),Nat.zero_le (β*f*(rate M a L*w))]

end
end FastLDMI.Global.Delivery
