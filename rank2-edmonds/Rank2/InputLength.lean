import Rank2.PolynomialCost

/-! Binary input length. For nonempty row and column sets the explicit
entries already pay for all three dimensions. Empty sides can be dispatched
before a single field operation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Pencil Polynomial

def entries {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℚ) :=
  ∑ i, ∑ j, bits (A i j)

variable {I J : Type} [Fintype I] [Fintype J]

theorem entries_small (A : Matrix I J ℚ) : Small rational (entries A) A := by
  intro i j
  change bits (A i j) ≤ _
  have hi (i : I) : (∑ k, bits (A i k)) ≤ entries A :=
    Finset.single_le_sum (f := fun r => ∑ k, bits (A r k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (Finset.single_le_sum (f := fun k => bits (A i k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hi i)

theorem entries_card (A : Matrix I J ℚ) :
    Fintype.card I * Fintype.card J ≤ entries A := by
  calc
    _ = ∑ _i : I, ∑ _j : J, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Nat.le_add_right .. 

variable {n p m : ℕ}

def inputLength (a : Data n p m ℚ) : ℕ :=
  1 + entries (base a) + entries (u a) + entries (v a)

theorem input_small (a : Data n p m ℚ) : InputBound rational (inputLength a) a :=
  ⟨(entries_small _).mono (by unfold inputLength; omega),
    (entries_small _).mono (by unfold inputLength; omega),
    (entries_small _).mono (by unfold inputLength; omega)⟩

theorem dims_le (a : Data n p m ℚ) (hn : 0 < n) (hp : 0 < p) :
    n ≤ inputLength a ∧ p ≤ inputLength a ∧ m ≤ inputLength a := by
  have ha := entries_card (base a)
  have hu := entries_card (u a)
  simp only [Fintype.card_fin,line_size] at ha hu
  have hi := (Nat.le_mul_of_pos_right n hp).trans ha
  have hj := (Nat.le_mul_of_pos_left p hn).trans ha
  have hk := (Nat.le_mul_of_pos_left (m*2) hn).trans hu
  unfold inputLength
  omega

structure NonemptyInput where
  n : ℕ
  p : ℕ
  m : ℕ
  a : Data n p m ℚ
  hn : 0 < n
  hp : 0 < p

theorem grid_polynomial (C G G' : ℕ) : ∃ P : ℕ[X], ∀ n p m : ℕ,
    0 < n → 0 < p → ∀ a : Data n p m ℚ,
    Grid.gridBits C G G' n p m (inputLength a) ≤ P.eval (inputLength a) := by
  let L := fun x : NonemptyInput => inputLength x.a
  have h := fun x : NonemptyInput => dims_le x.a x.hn x.hp
  have hn : Poly L NonemptyInput.n := Poly.basic fun x => (h x).1
  have hp : Poly L NonemptyInput.p := Poly.basic fun x => (h x).2.1
  have hm : Poly L NonemptyInput.m := Poly.basic fun x => (h x).2.2
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  obtain ⟨P,hP⟩ := Poly.grid C G G' hn hp hm hl
  exact ⟨P,fun n p m hn hp a => hP ⟨n,p,m,a,hn,hp⟩⟩

end Rank2
