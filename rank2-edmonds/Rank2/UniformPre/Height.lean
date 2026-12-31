import Rank2.UniformPre.Speed
import Rank2.InputLength

/-! A bound that composes with another polynomial-height procedure.
An empty original side has its own constant bound; no large dimension
is inferred from the absence of input cells. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Polynomial

theorem poly {α : Type} {L x y z a : α → ℕ} (C : ℕ)
    (hx : Poly L x) (hy : Poly L y) (hz : Poly L z) (ha : Poly L a) :
    Poly L (fun t => peak C (x t) (y t) (z t) (a t)) := by
  have hN : Poly L (fun t => span (x t) (y t) (z t)) :=
    ((Poly.const _ 2).mul ((((Poly.const _ 1).add hx).add hy).add hz)).mono
      (fun _ => span_le ..)
  have hh := (Poly.const L C).mul hN
  have hg := (Poly.const L C).mul ((Poly.const L 4).mul hN)
  apply ((hN.prepare hh hg ha).add (Poly.const _ 7)).mono
  intro t
  simp only [peak,heightCore,allowance,reserve]
  split <;> omega

theorem peak_polynomial (C : ℕ) :
    ∃ P : ℕ[X], ∀ n p m : ℕ, ∀ a : Data n p m ℚ,
      peak C n p m (inputLength a) ≤ P.eval (inputLength a) := by
  let L := fun x : NonemptyInput => inputLength x.a
  have h := fun x : NonemptyInput => dims_le x.a x.hn x.hp
  have hn : Poly L NonemptyInput.n := Poly.basic fun x => (h x).1
  have hp : Poly L NonemptyInput.p := Poly.basic fun x => (h x).2.1
  have hm : Poly L NonemptyInput.m := Poly.basic fun x => (h x).2.2
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  obtain ⟨P,hP⟩ := poly C hn hp hm hl
  refine ⟨P+7,fun n p m a => ?_⟩
  rw [eval_add,eval_ofNat]
  by_cases he : n=0 ∨ p=0
  · simp only [peak,heightCore,ite_eq_left he]
    omega
  exact (hP ⟨n,p,m,a,by omega,by omega⟩).trans (Nat.le_add_right ..)

/-- For use after reducing the dimensions, bound the length of the
whole new input, including its many zero coefficients. -/
def newLength (m b : ℕ) := 1+32*(m*m)*b

private theorem total {I J : Type} [Fintype I] [Fintype J]
    {A : Matrix I J ℚ} (h : Small Rank2.rational b A) :
    entries A ≤ Fintype.card I * (Fintype.card J * b) := by
  calc
    _ ≤ ∑ _i : I, ∑ _j : J, b :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp

theorem length_le {y : Reduced m ℚ} (h : Pencil.InputBound Rank2.rational b y) :
    inputLength y ≤ newLength m b := by
  have ht := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (total h.1) 1) (total h.2.1)) (total h.2.2)
  simp only [line_size,Fintype.card_fin] at ht
  refine ht.trans ?_
  unfold newLength
  exact le_of_eq (by ring)

theorem newLength_polynomial (C : ℕ) :
    ∃ P : ℕ[X], ∀ n p m : ℕ, 0 < n → 0 < p → ∀ a : Data n p m ℚ,
      newLength m (peak C n p m (inputLength a)) ≤ P.eval (inputLength a) := by
  obtain ⟨P,hP⟩ := peak_polynomial C
  refine ⟨1+32*(X*X)*P,fun n p m hn hp a => ?_⟩
  have hm := (dims_le a hn hp).2.2
  simp only [eval_add,eval_one,eval_mul,eval_ofNat,eval_X,newLength]
  exact Nat.add_le_add_left (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)) (hP n p m a)) _

end Rank2.UniformPre
