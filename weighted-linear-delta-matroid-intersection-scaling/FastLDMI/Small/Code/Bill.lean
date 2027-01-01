import FastLDMI.Small.Code.Masks

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


def weight (v : Axis V) (C : Finset V) (B : ℕ) := extent v C*(B+1)
def bill (v : Axis V) (C : Finset V) (B : ℕ) :=
  1000000*weight v C B*(3*C.card-1) + 60*C.card^3

theorem weight_le (v : Axis V) (C : Finset V) (B : ℕ) :
    v.len+1 ≤ extent v C ∧ extent v C ≤ weight v C B :=
  ⟨Nat.le_add_right ..,Nat.le_mul_of_pos_right _ (Nat.succ_pos B)⟩

theorem base_bill (v : Axis V) (z : h ∈ C) (B : ℕ) :
    1000000*extent v C ≤ bill v C B := by
  have c := card_pos.mpr (show C.Nonempty from ⟨h,z⟩)
  have u := Nat.mul_le_mul_left 1000000 (weight_le v C B).2
  exact u.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < 3*C.card-1)).trans
    (Nat.le_add_right ..))

theorem total_sons (z : Surface P (inside C) b L) :
    (∑ i ∈ sons C b.m, (3*(part C b.m i).card-1)) + (sons C b.m).card = 3*C.card := by
  have t : (∑ i ∈ sons C b.m, ((3*(part C b.m i).card-1)+1)) =
      ∑ i ∈ sons C b.m, 3*(part C b.m i).card := by
    apply sum_congr rfl
    intro i d
    have := card_pos.mpr (show (part C b.m i).Nonempty from ⟨i,childAt d⟩)
    omega
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_one,← mul_sum,partition z] using t

theorem kids_bill (v : Axis V) (C : Finset V) (m : V → V) (B : ℕ) :
    (∑ i ∈ sons C m, bill v (part C m i) B) ≤
    1000000*weight v C B*(∑ i ∈ sons C m, (3*(part C m i).card-1)) +
      60*(∑ i ∈ sons C m, (part C m i).card^3) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply Nat.add_le_add_right
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add_left (Nat.pow_le_pow_left (card_le_card (smaller ..)) 2) _

theorem allocation (v : Axis V) (y : Branch P (inside C) h q L l f b M) (B : ℕ) :
    200*(v.len+1)*((sons C b.m).card+1) + (∑ i ∈ sons C b.m, bill v (part C b.m i) B) +
      (524000*extent v C*(B+1)+60*crosses C b.m) ≤ bill v C B := by
  have a := kids_bill v C b.m B
  have d := total_sons y.low
  have t := strict y
  have e := crosscube y.low
  let k := (sons C b.m).card
  let F := weight v C B
  have z : v.len+1 ≤ F := (weight_le v C B).1.trans (weight_le v C B).2
  have h₀ : (∑ i ∈ sons C b.m, (3*(part C b.m i).card-1)) + (k-1) = 3*C.card-1 := by
    unfold k; omega
  have t₀ : 200*(v.len+1)*(k+1) + 524000*extent v C*(B+1) ≤ 1000000*F*(k-1) := by
    have t₁ : 200*(k+1)+524000 ≤ 1000000*(k-1) := by unfold k; omega
    rw [mul_assoc 524000]
    change _ + 524000*F ≤ _
    calc
      _ ≤ (200*(k+1)+524000)*F := by nlinarith [Nat.mul_le_mul_right (k+1) z]
      _ ≤ _ := by rw [mul_right_comm 1000000]; exact Nat.mul_le_mul_right _ t₁
  rw [bill,← h₀,Nat.mul_add (1000000*weight v C B)]
  unfold F k at *
  omega


end
end FastLDMI.Small.Code
