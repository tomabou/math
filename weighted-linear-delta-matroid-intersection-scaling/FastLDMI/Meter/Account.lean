import FastLDMI.Meter.Pairs

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Hunt.Code
variable {B n : ℕ} {D : Finset V}

def energy (n B : ℕ) (C : Finset V) (x : Store V K) : ℤ :=
  ∑ i ∈ C, ((n:ℤ)*tall B C x i + volume C x i)

def rate (n B : ℕ) (C : Finset V) : ℤ :=
  (C.card:ℤ)*((n:ℤ)*heightRate B C + (C.card:ℤ))

def credit (n B : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) :=
  energy n B C x + rate n B C * u - energy n B C y

theorem credit_eq (n B : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) :
    credit n B C x y u =
      ∑ i ∈ C, ((n:ℤ)*dropAt B C x y u i + loss C x y u i) := by
  simp only [credit,energy,rate,dropAt,loss,sum_sub_distrib,sum_add_distrib,mul_add,mul_sub,
    sum_const,nsmul_eq_mul,← mul_sum]
  ring

theorem credit_lift (n B : ℕ) (t : 0 < u) (z : Lift C x y u) : credit n B C x y u = 0 := by
  rw [credit_eq]
  refine sum_eq_zero fun i r => ?_
  simp only [dropAt,tall_lift (B:=B) t z r,sub_self,mul_zero,zero_add,loss,volume_lift z r]

theorem credit_nonneg (n B : ℕ) (t : 0 ≤ u) (z : Shift C x y u) :
    0 ≤ credit n B C x y u := by
  rw [credit_eq]
  exact sum_nonneg fun i e => add_nonneg
    (mul_nonneg (Int.ofNat_nonneg _) (dropAt_nonneg t z e)) (loss_nonneg z e)

theorem credit_pairs (n B : ℕ) (t : 0 < u) (z : Shift C x y u) :
    (pairs y.m C : ℤ) ≤ credit n B C x y u := by
  rw [pair_count C y,credit_eq]
  exact sum_le_sum fun i e => le_add_of_nonneg_of_le
    (mul_nonneg (Int.ofNat_nonneg _) (dropAt_nonneg t.le z e)) (loss_apart t z e)

theorem credit_add (n B : ℕ) (C : Finset V) (x y w : Store V K) (u l : ℤ) :
    credit n B C x w (u+l) = credit n B C x y u + credit n B C y w l := by
  simp only [credit]; ring

theorem credit_refl (n B : ℕ) (C : Finset V) (x : Store V K) : credit n B C x x 0 = 0 := by
  simp [credit]


end
end FastLDMI.Meter
