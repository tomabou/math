import Rank2.Forest.PrimalPost

/-! A polynomial height bound for the full construction including the
last dense elimination. Only the magnitudes of the two kinds of stage
increments are repeated, not the peak cost of the Gaussian pivots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Run Code Pencil Polynomial Assembly Extension

structure Scale where
  n : ℕ
  p : ℕ
  m : ℕ
  b : ℕ
  bound : n ≤ b ∧ p ≤ b ∧ m ≤ b

theorem bits_poly_of_le (P Q H J : ℕ[X]) (C G G' E F c : ℕ) : ∃ R : ℕ[X],
    (∀ x, 2 ≤ R.eval x) ∧ ∀ n p m : ℕ, 0 < n → 0 < p → ∀ (a : Data n p m ℚ) (b : ℕ),
    inputLength a ≤ b →
    installH (postH (workH P Q H C G G' E F n p m (capacity c m)) J n p m) (capacity c m)
      b ≤ R.eval b := by
  let L := Scale.b
  have h := Scale.bound
  have hn : Poly L Scale.n := Poly.basic fun x => (h x).1
  have hp : Poly L Scale.p := Poly.basic fun x => (h x).2.1
  have hm : Poly L Scale.m := Poly.basic fun x => (h x).2.2
  have hl : Poly L L := Poly.basic fun _ => le_rfl
  have ht := (Poly.const _ 2).mul ((((Poly.const _ 1).add hn).add hp).add hm)
  have hw := (Poly.const _ 1).add hm
  have hd : Poly L (fun x => capacity c x.m) := by
    simp only [capacity,pow_two]
    exact (Poly.const _ c).mul (hw.mul hw)
  have hz : Poly L (fun x => logarithm (capacity c x.m)) :=
    (hd.add (Poly.const _ 1)).mono fun _ => logarithm_bound _
  have ha := ((Poly.const _ 2).mul hz).add (Poly.const _ 2)
  have hb := hl.add ha
  have hpre := ht.prepare ((Poly.const _ C).mul ht) ((Poly.const _ G).mul
    ((Poly.const _ 4).mul ht)) hb
  have hu := ((hb.add hpre).add (Poly.const _ 5))
  have hg := Poly.const L G'
  have hv := hu.add (pass_poly P hm hd hg hu (Poly.const _ 2))
  have hx := (hu.add hd).add hm
  have hi := (Poly.const _ 2).add (Poly.eval P hx)
  have hs := hi.add (hm.mul (Poly.eval Q hx))
  have hr := Poly.eval H ((((hm.add hd).add hg).add hu).add hs)
  have hseek := ((hv.add hr).add hs).add (Poly.const _ 2)
  have hstage := (hb.add hpre).add hseek
  have he := (Poly.const _ E).mul ht
  have h₁ := ht.product he hstage (hstage.add (Poly.const _ 2))
  have hform := (hstage.add (ht.product he h₁ hstage)).add (Poly.const _ 3)
  have h₄ := (Poly.const _ 4).mul ht
  have hfinal := hform.add (h₄.gauss hform ((Poly.const _ F).mul h₄))
  have hwt := hstage.add hfinal
  have hj := Poly.eval J (((hn.add hp).add hm).add (hb.add hwt))
  obtain ⟨R,hR⟩ := ha.add (hwt.add hj)
  exact ⟨R+Polynomial.C 2,fun _ => by simp,fun n p m hn hp a b hb => by
    rw [eval_add,eval_C]
    obtain ⟨in',ip,im⟩ := dims_le a hn hp
    exact Nat.add_le_add_right (hR ⟨n,p,m,b,in'.trans hb,ip.trans hb,im.trans hb⟩) 2⟩

theorem bits_poly (P Q H J : ℕ[X]) (C G G' E F c : ℕ) : ∃ R : ℕ[X],
    (∀ x, 2 ≤ R.eval x) ∧ ∀ n p m : ℕ, 0 < n → 0 < p → ∀ a : Data n p m ℚ,
    installH (postH (workH P Q H C G G' E F n p m (capacity c m)) J n p m) (capacity c m)
      (inputLength a) ≤ R.eval (inputLength a) := by
  obtain ⟨R,hR,h⟩ := bits_poly_of_le P Q H J C G G' E F c
  exact ⟨R,hR,fun n p m hn hp a => h n p m hn hp a _ le_rfl⟩

end Rank2.Primal

