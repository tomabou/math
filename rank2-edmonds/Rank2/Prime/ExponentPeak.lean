import Rank2.Prime.ExponentBuild

/-! A uniform height polynomial for the original and the second recovery calls.
An empty outer dimension skips the second call entirely. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Polynomial

variable {n p m b : ℕ}

theorem entries_upper {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℚ}
    (ha : Small rational b A) :
    entries A ≤ Fintype.card I * (Fintype.card J * b) := by
  calc
    _ ≤ ∑ _i : I, ∑ _j : J, b :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ha i j
    _ = _ := by simp

def volume (n p m b : ℕ) :=
  1 + side n m * (side p m * (b+5)) +
    side n m * (m * 2 * (b+5)) + m*2 * (side p m * (b+5))

theorem input_upper (a : Data n p m ℚ) (y : Primal.Report n p m) :
    inputLength (input a y) ≤ volume n p m (inputLength a) := by
  have ⟨hc,hu,hv⟩ := build_bounded (input_small a) y
  have hh := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (entries_upper hc) 1) (entries_upper hu))
    (entries_upper hv)
  simp only [line_size,Fintype.card_fin] at hh
  exact hh

theorem polynomial (P Q : ℕ[X]) :
    ∃ R : ℕ[X], ∀ {n p m : ℕ}, 0 < n → 0 < p → ∀ a : Data n p m ℚ,
      ∀ y : Primal.Report n p m,
      P.eval (inputLength a) + (inputLength a + 5 + Q.eval (inputLength (input a y))) ≤
        R.eval (inputLength a) := by
  let L := fun x : NonemptyInput => inputLength x.a
  have h := fun x : NonemptyInput => dims_le x.a x.hn x.hp
  have hn : Poly L NonemptyInput.n := Poly.basic fun x => (h x).1
  have hp : Poly L NonemptyInput.p := Poly.basic fun x => (h x).2.1
  have hm : Poly L NonemptyInput.m := Poly.basic fun x => (h x).2.2
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  have hv := hm.mul (Poly.const _ 2)
  have h1 := hv.add hn
  have h2 := hv.add hp
  have hb := hl.add (Poly.const _ 5)
  have h3 : Poly L (fun x => volume x.n x.p x.m (L x)) :=
    (((Poly.const _ 1).add (h1.mul (h2.mul hb))).add (h1.mul (hv.mul hb))).add
      (hv.mul (h2.mul hb))
  obtain ⟨R,hR⟩ := (Poly.eval P hl).add (hb.add (Poly.eval Q h3))
  refine ⟨R,fun {n p m} hn hp a y => ?_⟩
  exact (Nat.add_le_add_left (Nat.add_le_add_left
    (eval_mono Q (input_upper a y)) _) _).trans (hR ⟨n,p,m,a,hn,hp⟩)

end Rank2.Exponent

