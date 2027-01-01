import FastLDMI.Global.Join.Margin
import FastLDMI.Window.Weak.Profile
import FastLDMI.External.Main
import FastLDMI.Tier.Readings.Price

/-! # All matrix, packet and weak price coefficients -/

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

/-- A fixed family of matrix programs and its analysis. The four real
constants occur exclusively in the analysis. -/
structure Arithmetic (ε : ℝ) where
  kernels : MM.Kernels
  wide : ℝ
  thin : ℝ
  schur : ℝ
  menu : ℝ
  valid : MM.Realizes kernels ε wide thin schur menu

namespace Arithmetic
variable (q : Arithmetic ε)

def exchange (N : ℕ) :=
  DTree.Admission.price q.schur q.menu ε N +
    Tier.Maximum.rate q.thin q.schur q.menu ε N

def fuel (N : ℕ) := 1+⌈q.wide*(N:ℝ)^ε⌉₊+⌈q.thin*(N:ℝ)^ε⌉₊
def weak (N : ℕ) := Gliding.Weak.fare q.menu ε N
def patch (N : ℕ) := External.fee 4 (q.fuel N)
def tariff (N : ℕ) := Tier.Readings.overhead (q.exchange N) (q.weak N) (q.patch N) N

def basePrice (N : ℕ) := 230 + 4*q.tariff N + (300*1200000)*q.exchange N
def lowPrice (D N : ℕ) := Lower.fee N (q.basePrice N) (ratio N) D (degreeScale D N)

theorem fleet : Gliding.Flight.Fleet q.kernels.menu ε q.menu :=
  ⟨q.valid.menu,q.valid.menu.good,q.valid.positive.le⟩

theorem exchange_ok : Series q.exchange ε :=
  Series.together
    (p:=DTree.Admission.price q.schur q.menu ε)
    (q:=Tier.Maximum.rate q.thin q.schur q.menu ε)
    ⟨2,_,fun _ p => DTree.Admission.profile q.valid p⟩
    ⟨1,_,fun _ p => Tier.Maximum.profile q.valid p⟩

theorem fuel_ok : Series q.fuel ε :=
  ((Series.ceiling q.valid.wide.pos.le q.valid.positive.le).initial 1).together
    (Series.ceiling q.valid.thin.pos.le q.valid.positive.le)

theorem weak_ok : Series q.weak ε :=
  ⟨2,_,fun _ p => Gliding.Weak.profile q.fleet p⟩

theorem patch_ok : Series q.patch ε := q.fuel_ok.factor (21000000*(4+1))

theorem tariff_ok : Series q.tariff ε := by
  have r := (q.exchange_ok.factor 120016).constant 1260
  have b := ((q.weak_ok.factor 32).constant 6000).right ((Series.logarithm.factor 2).constant 1)
  exact ((r.together b).constant 800).together (q.patch_ok.factor 5)

theorem base_ok : Series q.basePrice ε :=
  ((q.tariff_ok.factor 4).initial 230).together (q.exchange_ok.factor (300*1200000))

theorem low_ok (p : 0 < D) : Series (q.lowPrice D) (ε+exponent D) := by
  have a := (q.base_ok.factor 32).extend (show ε ≤ ε+exponent D by
    exact le_add_of_nonneg_right (Series.scale p).nonneg)
  have b := (Series.bump_ok p).times (q.base_ok.factor 3)
  rw [add_comm] at b
  exact a.together b

theorem fuel_bounds (N : ℕ) :
    1 ≤ q.fuel N ∧ q.wide*(N:ℝ)^ε ≤ q.fuel N ∧ q.thin*(N:ℝ)^ε ≤ q.fuel N :=
  ⟨by unfold fuel; omega,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_right ..))),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))⟩

theorem low_exact (D N M : ℕ) :
    Lower.fee N (q.basePrice N*N*M) (ratio N) D (degreeScale D N) =
      q.lowPrice D N*N*M := by
  unfold lowPrice Lower.fee
  ring

end Arithmetic

end
end FastLDMI.Global
