import FastLDMI.MM.Exponent
import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound
import Mathlib.Data.Matrix.Mul

/-!
Apply the OpenAI integral rank theorem once, before all input sizes and
fields. All numerical work from this point is the scalar program of
`FastLDMI.MM.Run`. The only mathematical information used from the
spectrum bound is a finite integer bilinear identity, its dimensions
and its strict rank inequality.
-/

namespace FastLDMI.MM
open OAI.LinearAlgebra.MatrixExponent

/-- Existence of dimensions and the finite integer coefficient tables. -/
theorem format_exists {x y z t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : Rectangle.U x y z < t) : ∃ s : Seed, Format s x y z t := by
  obtain ⟨q,a,b,c,r,hq,ha,hb,hc,hr,hgap⟩ := Integral.witness hx hy hz ht
  have hq0 : 0 < q := by omega
  have ha0 := (Rectangle.side_pos hq0 x).trans_le ha
  have hb0 := (Rectangle.side_pos hq0 y).trans_le hb
  have hc0 := (Rectangle.side_pos hq0 z).trans_le hc
  have hs := hr.areas (Int.castRingHom ℚ) ha0 hb0 hc0
  rw [max_le_iff, max_le_iff] at hs
  obtain ⟨p,u,v,h⟩ := hr
  let w : Tables ℤ a b c r :=
    (fun l i j => p l (i,j),fun l i j => u l (i,j),fun l i j => v l (i,j))
  have hw : Identity w := fun i l k j i' j' => h (i,l) (k,j) (i',j')
  have ar : Areas a b c r :=
    ⟨ha0,hb0,hc0,hs.1,hs.2.1,by rw [mul_comm]; exact hs.2.2⟩
  exact ⟨⟨q,hq,a,b,c,r,w⟩,hw,ar,ha,hb,hc,hgap⟩

theorem rectangular {x y z ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hε : 0 < ε) :
    ∃ (s : Seed) (C : ℝ), Certified s x y z (Rectangle.U x y z + ε) C := by
  obtain ⟨s,g⟩ := format_exists hx hy hz (lt_add_of_pos_right (Rectangle.U x y z) hε)
  have hU : 0 ≤ Rectangle.U x y z := by
    unfold Rectangle.U Rectangle.benchmark
    split_ifs <;> positivity
  exact ⟨s, g.certify hx hy hz (add_nonneg hU hε.le)⟩

theorem square {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Seed) (C : ℝ), Certified s 1 1 1 (9/4 + ε) C := by
  have h : Rectangle.U 1 1 1 = 9/4 := by norm_num [Rectangle.U, Rectangle.benchmark]
  rw [← h]
  exact rectangular (by norm_num) (by norm_num) (by norm_num) hε

theorem narrow {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Seed) (C : ℝ), Certified s 1 1 (1/2) (2 + ε) C := by
  have h : Rectangle.U 1 1 (1/2) = 2 := by norm_num [Rectangle.U, Rectangle.benchmark]
  rw [show (2 : ℝ) + ε = Rectangle.U 1 1 (1/2) + ε by rw [h]]
  exact rectangular (by norm_num) (by norm_num) (by norm_num) hε

/-- Deterministic rectangular multiplication. The program and the time
constant are chosen before the field. The same execution gives the matrix
and exact cost, and the loop dimensions never have to be real-valued. -/
theorem rectangular_program {x y z ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hε : 0 < ε) :
    ∃ (s : Seed) (C : ℝ), 0 < C ∧ ∀ (F : Type) [CommRing F] (N m n k : ℕ),
    1 ≤ N → m ≤ ⌈(N : ℝ)^x⌉₊ → n ≤ ⌈(N : ℝ)^y⌉₊ → k ≤ ⌈(N : ℝ)^z⌉₊ →
    ∀ (X : Matrix (Fin m) (Fin k) F) (Y : Matrix (Fin k) (Fin n) F),
    ∃! z' : Result (Mat F m n), s.run N X Y = z' ∧ Matrix.of z'.value = X * Y ∧
      (z'.cost : ℝ) ≤ C * (N : ℝ)^(Rectangle.U x y z + ε) := by
  obtain ⟨s,C,g⟩ := rectangular hx hy hz hε
  refine ⟨s,C,g.pos,?_⟩
  intro F inst N m n k hN hm hn hk X Y
  obtain ⟨hv,ht⟩ := g.valid hN hm hn hk X Y
  refine ⟨s.run N X Y, ⟨rfl,?_,ht⟩,fun _ h => h.1.symm⟩
  rw [hv]
  ext i j
  rw [Matrix.mul_apply]
  rfl

end FastLDMI.MM
