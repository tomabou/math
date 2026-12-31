import Rank2.Prime.ParityKernel
import Rank2.PolynomialCost

/-! A common polynomial bounds a transition at any depth. Only dimensions
and the original scale of the panel enter this polynomial. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Polynomial



def Ceiling (C G : ℕ) (P : ℕ[X]) : Prop :=
  ∀ n N b, n ≤ N → shiftedH n (C*n) (G*(4*n)) b (probeH N b) ≤ P.eval (N+b)

private structure Sizes where
  n : ℕ
  N : ℕ
  b : ℕ
  fits : n ≤ N

theorem ceiling (C G : ℕ) : ∃ P, Ceiling C G P := by
  let L := fun x : Sizes => x.N + x.b
  have hN : Poly L Sizes.N := Poly.basic fun _ => Nat.le_add_right ..
  have hn : Poly L Sizes.n := hN.mono Sizes.fits
  have hb : Poly L Sizes.b := Poly.basic fun _ => Nat.le_add_left ..
  have hc := (Poly.const L C).mul hn
  have hg := (Poly.const L G).mul ((Poly.const L 4).mul hn)
  have ht := hb.add (Poly.const L 2)
  have hi := hN.inverse (((Poly.const L 2).mul hb).add (Poly.const L 8))
  have hh := hN.times (hN.times hb hi) hb
  have hz := hn.product hc ht hh
  have hp := ((Poly.const L 7).add (hn.product hc hz ht)).add (Poly.const L 3)
  have hr := hn.solve hg hp
  have hl := hn.product hc (hn.product hc hh ht) hr
  obtain ⟨P,hP⟩ := (hh.add (hn.product hc hl hz)).add (Poly.const L 3)
  exact ⟨P,fun n N b h => hP ⟨n,N,b,h⟩⟩

end Rank2.Parity

