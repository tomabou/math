import FastLDMI.Global.Delivery.Process

/-! # Two tags per dyadic level and one shared debt -/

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

structure Menu (S : Finset ℕ) (H : List Tag) : Prop where
  once : H.Nodup
  all : ∀ g, g ∈ H ↔ g.1 ∈ S

theorem Menu.total (h : Menu S H) (f : ℕ → ℕ) :
    (H.map fun g => f g.1).sum = 2 * ∑ L ∈ S, f L := by
  have e : H.toFinset = S ×ˢ (univ : Finset Bool) := by
    ext i; simp [h.all]
  rw [← List.sum_toFinset _ h.once,e,sum_product,Finset.mul_sum]
  simp

def stock (S : Finset ℕ) (M a : ℕ) (l : Pack V K) :=
  (Pressure.plan Stage.test S).debt M a l

theorem listed (h : Menu S H) :
    duration β γ R M a m n l H = 3+2*(S.card*(7+factor β γ R * plain M m n (mass l))+
        factor β γ R * stock S M a l) := by
  unfold duration
  rw [h.total (fun L => 7+rowTime β γ R M L a m n l)]
  simp only [rowTime,mul_add,← add_assoc,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    stock,Schedule.debt,Schedule.cost,Pressure.plan,Finset.mul_sum,count,Nat.cast_id]

end
end FastLDMI.Global.Delivery
