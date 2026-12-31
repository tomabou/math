import Rank2.Forest.GridPost

/-! Polynomial peak bound. The number of panels does not enter the
degree of the height polynomial. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Large Large.Scheme Polynomial Primal

variable {I : Type} {L n h g b : I → ℕ}

theorem polyRoof (hn : Poly L n) (hh : Poly L h) (hg : Poly L g) (hb : Poly L b)
    (k : ℕ) : Poly L (fun x => roof (n x) (h x) (g x) (b x) k) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    have ht := ((Poly.const L 4).mul hn).gauss ih hg
    exact (((((hn.product hh ih ih).add (hn.inverse ih)).add ht).add ih).add ih).add
      (Poly.const _ 5)

theorem polyCost (C G : ℕ) : ∃ J : ℕ[X], ∀ n p m b : ℕ,
    let N := 2*extent n p m
    let R := 2*width m
    let B := 2*side m
    conversionH N (C*N) (G*(4*N)) R (C*R) (G*(4*R)) B (C*B) (G*(4*B)) (b+2) ≤
      J.eval (n+p+m+b) := by
  let L := fun x : ℕ × ℕ × ℕ × ℕ => x.1+x.2.1+x.2.2.1+x.2.2.2
  have hn : Poly L (fun x => x.1) := Poly.basic (by intro x;unfold L;omega)
  have hp : Poly L (fun x => x.2.1) := Poly.basic (by intro x;unfold L;omega)
  have hm : Poly L (fun x => x.2.2.1) := Poly.basic (by intro x;unfold L;omega)
  have hb : Poly L (fun x => x.2.2.2 + 2) :=
    (Poly.basic (by intro x;unfold L;omega)).add (Poly.const _ 2)
  have hN := (Poly.const _ 2).mul ((((Poly.const _ 1).add hn).add hp).add hm)
  have hw := (Poly.const _ 1).add hm
  have hR := (Poly.const _ 2).mul hw
  have hs : Poly L (fun x => side x.2.2.1) :=
    (hw.add (Poly.const _ 1)).mono fun x => Nat.add_le_add_right (Nat.sqrt_le_self _) _
  have hB := (Poly.const _ 2).mul hs
  have hC := Poly.const L C
  have hG := Poly.const L G
  have h₄ := Poly.const L 4
  have he := hN.product (hC.mul hN) hb (hb.add (Poly.const _ 2))
  have hf := (hb.add (hN.product (hC.mul hN) he hb)).add (Poly.const _ 3)
  have hi := polyRoof hN (hC.mul hN) (hG.mul (h₄.mul hN)) hf 7
  have h₁ := polyRoof hR (hC.mul hR) (hG.mul (h₄.mul hR)) hi 7
  have h₂ := polyRoof hB (hC.mul hB) (hG.mul (h₄.mul hB)) h₁ 5
  have hd := hf.add ((h₄.mul hN).gauss hf (hG.mul (h₄.mul hN)))
  have ht := hd.add ((hb.add hb).add (Poly.const _ 3))
  obtain ⟨J,hJ⟩ := (hi.add h₂).add ht
  exact ⟨J,fun n p m b => hJ (n,p,m,b)⟩

end Rank2.Triple
