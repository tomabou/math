import FastLDMI.Global.Join.Supply

/-! # Calculus of uniform cost coefficients -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

namespace Series

variable {p q : ℕ → ℕ} {η : ℝ}

theorem mono (a : Series p ε) (h : ∀ n, 0 < n → q n ≤ p n) : Series q ε := by
  obtain ⟨r,C,b⟩ := a
  exact ⟨r,C,fun n s => (b n s).mono (h n s)⟩

theorem nonneg (a : Series p ε) : 0 ≤ ε := by
  obtain ⟨_,_,h⟩ := a
  exact (h 1 (by decide)).nonneg

theorem extend (a : Series p ε) (b : ε ≤ η) : Series p η := by
  obtain ⟨r,C,h⟩ := a
  exact ⟨r,C,fun n s => (h n s).grow s le_rfl b⟩

theorem times (a : Series p ε) (b : Series q η) :
    Series (fun n => p n * q n) (ε+η) := by
  obtain ⟨r,C,h⟩ := a
  obtain ⟨l,A,k⟩ := b
  exact ⟨_,_,fun n s => (h n s).times (k n s) s⟩

theorem together (a : Series p ε) (b : Series q ε) :
    Series (fun n => p n + q n) ε := by
  obtain ⟨r,C,h⟩ := a
  obtain ⟨l,A,k⟩ := b
  refine ⟨max r l,C+A,fun n s => ?_⟩
  simpa only [max_self] using (h n s).plus (k n s) s

theorem fixed (d : ℕ) : Series (fun _ => d) 0 :=
  ⟨0,_,fun n _ => Profile.fixed d n⟩

theorem logarithm : Series bits 0 := ⟨1,_,fun n _ => Profile.bit n⟩

theorem ceiling (h : 0 ≤ a) (t : 0 ≤ ε) :
    Series (fun n => ⌈a*(n:ℝ)^ε⌉₊) ε :=
  ⟨0,_,fun _ s => Profile.ceil s h t⟩

theorem pow (x : Series p ε) (d : ℕ) : Series (fun n => (p n)^d) (ε*d) := by
  obtain ⟨r,C,h⟩ := x
  exact ⟨_,_,fun n s => (h n s).power d⟩

theorem logPow (x : Series p 0) (d : ℕ) : Series (fun n => (p n)^d) 0 := by
  simpa only [zero_mul] using x.pow d

theorem left (a : Series p 0) (b : Series q ε) :
    Series (fun n => p n * q n) ε := by simpa only [zero_add] using a.times b

theorem right (a : Series p ε) (b : Series q 0) :
    Series (fun n => p n * q n) ε := by simpa only [add_zero] using a.times b

theorem factor (x : Series p ε) (d : ℕ) :
    Series (fun n => d*p n) ε := (fixed d).left x

theorem constant (x : Series p ε) (d : ℕ) :
    Series (fun n => p n + d) ε := x.together ((fixed d).extend x.nonneg)

theorem initial (x : Series p ε) (d : ℕ) :
    Series (fun n => d + p n) ε := ((fixed d).extend x.nonneg).together x

theorem logLimit : Series largeLimit 0 := logarithm.factor 1000000

theorem coefficient : Series (fun n => coeff (largeLimit n)) 0 :=
  ((((logLimit.constant 1).factor 2).initial 1).factor 4).constant 1

theorem meter (x : Series p ε) : Series (fun n => meterRate (largeLimit n) (p n)) ε :=
  (x.right coefficient).right (logLimit.constant 2)

end Series

end
end FastLDMI.Global
