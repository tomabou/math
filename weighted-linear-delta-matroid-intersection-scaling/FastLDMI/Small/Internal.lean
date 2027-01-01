import FastLDMI.Small.Code.Solve

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

variable [DecidableEq K]

theorem local_bound (v : Axis V) (a : v.len ≤ n) (t : r^2 ≤ 4*n)
    (b : C.card < r) (c : h ∈ C) (d : D.Nonempty) (A : ℕ) :
    8+Code.bill v C (A*D.card) ≤ 20000000*(A+1)*(n*C.card+C.card^3)*D.card := by
  have h₁ := Nat.pow_le_pow_left b.le 2
  have h₂ : 0 < C.card := card_pos.mpr ⟨h,c⟩
  have h₃ : 1 ≤ D.card := card_pos.mpr d
  have h₄ : 1 ≤ n := by have := Nat.pow_le_pow_left (show 1 ≤ C.card from h₂) 2; omega
  have h₅ : extent v C ≤ 6*n := by unfold extent; omega
  have b₁ : Code.weight v C (A*D.card) ≤ (6*n)*((A+1)*D.card) :=
    Nat.mul_le_mul h₅ (by rw [Nat.add_mul,one_mul]; omega)
  have b₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 1000000 b₁)
    (Nat.sub_le (3*C.card) 1)
  have h₆ : (C.card)^3 ≤ (A+1)*C.card^3*D.card :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos A)).trans (Nat.le_mul_of_pos_right _ h₃)
  have h₇ : 1 ≤ C.card^3 := Nat.one_le_pow 3 _ h₂
  unfold Code.bill
  nlinarith [Nat.zero_le (A*n*C.card*D.card)]

theorem internal (v : Axis V) (z : Given r A P Q C D h x L) (a : v.len ≤ n) (t : r^2 ≤ 4*n) :
    (Code.solve v C h x D P.mate P.pay Q.pay).Ensures
      (Correct r (A*D.card) P Q C D h x.q L (x.nodes h))
      (20000000*(A+1)*(n*C.card+C.card^3)*D.card) :=
  (Code.solve_ok v z).mono (local_bound v a t z.bound z.root z.nonempty A)


end
end FastLDMI.Small
