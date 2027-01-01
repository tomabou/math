import FastLDMI.Blocking.Pipe.Scalar.BandShape

/-! Fixed integer coefficient lists for the grid point, uniform in the base and the input field. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve

variable {K : Type} [Field K] [DecidableEq K] {r j m n p k : ℕ}

def Verified (s : MM.Seed) (a b c t C : ℕ) :=
  ∀ {F : Type} [Field F] {base i j l : ℕ}, 0 < base → i ≤ base^a → j ≤ base^b →
    l ≤ base^c → ∀ (X : MM.Mat F i l) (Y : MM.Mat F l j),
      (s.run base X Y).value = MM.product X Y ∧
      (s.run base X Y).cost ≤ C*base^(t+1)

theorem verify {a b c t : ℕ} (v : Rectangle.U a b c ≤ (t:ℝ)) :
    ∃ s C, Verified s a b c t C := by
  obtain ⟨s,L,h⟩ := MM.rectangular (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    (Nat.cast_nonneg c) (by norm_num : (0 : ℝ) < 1)
  refine ⟨s,⌈L⌉₊,?_⟩
  intro F inst base i j l u x y z X Y
  have w (m r : ℕ) (k : m ≤ base^r) : m ≤ ⌈(base:ℝ)^(r:ℝ)⌉₊ := by
    rw [Real.rpow_natCast]
    exact Nat.cast_le.mp ((show (m:ℝ) ≤ (base:ℝ)^r by exact_mod_cast k).trans (Nat.le_ceil _))
  obtain ⟨e,g⟩ := h.valid u (w _ _ x) (w _ _ y) (w _ _ z) X Y
  refine ⟨e,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,← Real.rpow_natCast]
  exact g.trans (mul_le_mul (Nat.le_ceil L)
    (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ base by exact_mod_cast u)
      (by push_cast;linarith)) (by positivity) (by positivity))

structure PairSeed where
  columns : MM.Seed
  pointers : MM.Seed

structure ValidPair (g : Shape) (s : PairSeed) (C : ℕ) : Prop where
  columns : Verified s.columns g.full g.pull g.half g.columnPrice C
  pointers : Verified s.pointers g.scan g.batch g.half g.checkPrice C

theorem Verified.mono {s : MM.Seed} {a b c t C C' : ℕ}
    (h : Verified s a b c t C) (l : C ≤ C') : Verified s a b c t C' := by
  intro F inst base i j k u x y z X Y
  obtain ⟨e,v⟩ := h u x y z X Y
  exact ⟨e,v.trans (Nat.mul_le_mul_right _ l)⟩

theorem pair_exists (g : Shape) : ∃ s C, ValidPair g s C := by
  obtain ⟨a,u,p⟩ := verify g.dp6
  obtain ⟨b,v,q⟩ := verify g.dp7
  exact ⟨⟨a,b⟩,max u v,p.mono (le_max_left ..),q.mono (le_max_right ..)⟩

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
