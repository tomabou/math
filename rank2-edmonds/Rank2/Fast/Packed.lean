import Rank2.Fast.Series
import Rank2.Fast.Cell
import Mathlib.Data.Finset.NatAntidiagonal

/-! Shared denominators for coefficient arrays. The denominator is a
proof witness only. In particular its size is never used as a source of
integer parallelism. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}

def Packed (g : Gauge K) (h : ℕ) (p : K[X]) :=
  ∃ d : K, ∀ i, Fits g d h (p.coeff i)

theorem Packed.mono (hp : Packed g b p) (hle : b ≤ c) : Packed g c p := by
  obtain ⟨d,h⟩ := hp
  exact ⟨d,fun i => (h i).mono hle⟩

theorem Packed.vec (hp : Packed g h p) (n : ℕ) : Stage.Bounded g (h+2) (Fast.vec n p) := by
  obtain ⟨d,h⟩ := hp
  exact fun _ => (h _).height_le

theorem Packed.reindex (hp : Packed g h p) (f : Fin n → ℕ) :
    Packed g h (poly (fun i => p.coeff (f i))) := by
  obtain ⟨d,h⟩ := hp
  refine ⟨d,fun i => ?_⟩
  rw [poly_peek,peek]
  split
  · exact h _
  · exact (h i).zero'

theorem Packed.cut (hp : Packed g h p) (n : ℕ) : Packed g h (Fast.cut n p) :=
  hp.reindex Fin.val

theorem packed_vec {a : Fin n → K} (ha : Stage.Bounded g h a) :
    Packed g (h*n) (poly a) := by
  obtain ⟨d,hd,hb,hf⟩ := Fits.common ha
  rw [Fintype.card_fin] at hb hf
  refine ⟨d,fun i => ?_⟩
  rw [poly_peek,peek]
  split
  · exact hf _
  · exact Fits.zero _ hd hb

theorem packed_one (g : Gauge K) : Packed g 0 1 := by
  refine ⟨1,fun i => ?_⟩
  rw [coeff_one]
  split
  · exact Fits.one _ one_ne_zero (ValidScale.one _)
  · exact Fits.zero _ one_ne_zero (ValidScale.one _)

theorem Packed.diff (hp : Packed g h p) : Packed g (h+2) (1+1-p) := by
  obtain ⟨d,h⟩ := hp
  refine ⟨d,fun i => ?_⟩
  rename_i hgt
  have hf := h i
  have he : Fits g d hgt ((1 : K[X]).coeff i) := by
    rw [coeff_one]
    split
    · exact Fits.one _ hf.1 hf.2.1
    · exact hf.zero'
  rw [coeff_sub,coeff_add]
  exact (he.add he).sub (hf.mono (Nat.le_succ _))

theorem Packed.low_product (hp : Packed g b p) (hq : Packed g c q) (n : ℕ) :
    Packed g (b+c+n) (Fast.cut n (p*q)) := by
  obtain ⟨d,hd⟩ := hp
  obtain ⟨e,he⟩ := hq
  have h₀ := (hd 0).mul (he 0)
  refine ⟨d*e,fun i => ?_⟩
  by_cases hi : i < n
  · rw [agree_cut _ _ i hi,coeff_mul]
    refine Fits.sum h₀.1 h₀.2.1 (fun j => (hd j.1).mul (he j.2)) ?_
    rw [Finset.Nat.card_antidiagonal]
    exact (show i+1 ≤ n from hi).trans (Nat.lt_two_pow_self.le)
  · rw [cut_short _ _ i (by omega)]
    exact h₀.zero'.mono (by omega)

theorem Packed.product (hp : Packed g b p) (hq : Packed g c q) (hs : Short n (p*q)) :
    Packed g (b+c+n) (p*q) := by
  simpa only [Fast.cut,hs.encode] using hp.low_product hq n

theorem Packed.improve (hp : Packed g b p) (hq : Packed g c q) (n : ℕ) :
    Packed g (c+(b+c+n+2)+n) (Fast.improve n p q) :=
  hq.low_product ((hp.low_product hq n).diff.cut n) n

end Rank2.Fast

