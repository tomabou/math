import Rank2.Assembly.Rational

/-! Polynomial peak bound at input height one. The argument of the
polynomial is the sum of the dimensions plus one, including dimensions
for which there are no field entries. -/
set_option autoImplicit false
namespace Rank2.Synth
open Polynomial Assembly Extension

theorem gauge_bound (P Q H : ℕ[X]) (C G G' c : ℕ) : ∃ R : ℕ[X], ∀ n p m : ℕ,
    finishH P Q H C G G' n p m (capacity c m) 1 ≤ R.eval (extent n p m) := by
  let L := fun x : ℕ × ℕ × ℕ => extent x.1 x.2.1 x.2.2
  have hn : Poly L (fun x => x.1) := Poly.basic fun x => by unfold L extent; omega
  have hp : Poly L (fun x => x.2.1) := Poly.basic fun x => by unfold L extent; omega
  have hm : Poly L (fun x => x.2.2) := Poly.basic fun x => by unfold L extent; omega
  have ht := (Poly.const _ 2).mul ((((Poly.const _ 1).add hn).add hp).add hm)
  have hb := ht.prepare ((Poly.const _ C).mul ht) ((Poly.const _ G).mul
    ((Poly.const _ 4).mul ht)) (Poly.const _ 1)
  have hw := (Poly.const _ 1).add hm
  have hd : Poly L (fun x => capacity c x.2.2) := by
    simp only [capacity,pow_two]
    exact (Poly.const _ c).mul (hw.mul hw)
  have hz : Poly L (fun x => logarithm (capacity c x.2.2)) :=
    (hd.add (Poly.const _ 1)).mono fun _ => Nat.add_le_add_right (Nat.log_le_self ..) _
  have ha := ((Poly.const _ 2).mul hz).add (Poly.const _ 2)
  have hu := (hb.add ha).add (Poly.const _ 5)
  have hg := Poly.const L G'
  have hv := hu.add (pass_poly P hm hd hg hu (Poly.const _ 2))
  have hx := (hu.add hd).add hm
  have hi := (Poly.const _ 2).add (Poly.eval P hx)
  have hs := hi.add (hm.mul (Poly.eval Q hx))
  have hr := Poly.eval H ((((hm.add hd).add hg).add hu).add hs)
  obtain ⟨R,hR⟩ := hb.add (ha.add (hv.add hr))
  exact ⟨R,fun n p m => hR (n,p,m)⟩

end Rank2.Synth
