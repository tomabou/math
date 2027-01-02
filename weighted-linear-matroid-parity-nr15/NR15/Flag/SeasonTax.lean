import NR15.Flag.SeasonPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Parameters
def maintenance (c : ℕ) (p : Size) :=
  10000*(c+1)*(spread c p+1)^2*(logFactor (total p)+1)
def buffer (c : ℕ) (p : Size) := 200*(2*logFactor (total p)+1)*(spread c p+1)
def expense (c : ℕ) (p : Size) : ℝ := ((maintenance c p * (total p * rank p) : ℕ) : ℝ)
def exponent (δ : ℝ) (c : ℕ) (p : Size) := (spread c p^2*(c+1))^⌈δ⌉₊
def ceiling (δ : ℝ) (c : ℕ) (p : Size) :=
  (4*(logFactor (spread c p * radius p)+1+1)+1) *
   (exponent δ c p * large c p * large c p * (64*Credit.scale (spread c p) (c+1)))

namespace Poly
theorem upkeep : Poly c (maintenance c) :=
  (((const _).mul (const _)).mul ((wide.add (const _)).pow 2)).mul (logs.add (const _))

theorem crest : Poly c (buffer c) :=
  ((const _).mul (((const _).mul logs).add (const _))).mul (wide.add (const _))

theorem power : Poly c (exponent δ c) :=
  ((wide.pow 2).mul (const _)).pow _

theorem limit : Poly c (ceiling δ c) :=
  (((const _).mul ((top.add (const _)).add (const _))).add (const _)).mul
    (((power.mul deep).mul deep).mul ((const _).mul scaled))

theorem all : Poly c (fun p =>
    2*spread c p + 2*maintenance c p + ceiling δ c p * buffer c p) :=
  (((const _).mul wide).add ((const _).mul upkeep)).add (limit.mul crest)
end Poly

variable (v : Sized c p) (t : 0 < δ)
include t v

theorem raise : Replay.power δ (spread c p * radius p) ≤
    (exponent δ c p:ℝ) * (rank p:ℝ)^δ := by
  let a := spread c p^2*(c+1)
  have h : 1 ≤ (a:ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (pow_pos (pos c p) _) (Nat.succ_pos _))
  have q : spread c p*radius p * (spread c p*radius p) ≤ a*rank p := by
    rw [show spread c p*radius p * (spread c p*radius p) = spread c p^2 * radius p^2 by ring]
    exact (Nat.mul_le_mul_left _ v.charge).trans_eq (Nat.mul_assoc _ _ _).symm
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr q) t.le).trans ?_
  rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil δ)).trans_eq ?_
  rw [Real.rpow_natCast,exponent,Nat.cast_pow]

theorem scale_bound : scalar δ c p ≤ (ceiling δ c p:ℝ) * (rank p:ℝ)^δ := by
  unfold scalar Credit.factor Credit.unit Replay.fee Replay.factor
  have l := raise v t
  have m (u : ℝ) (h : 0 ≤ u) := mul_le_mul_of_nonneg_right l h
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (m _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (by positivity)) ?_
  unfold ceiling
  push_cast
  exact le_of_eq (by ring)

omit t v in
structure Cover (δ : ℝ) (c k : ℕ) : Prop where
  size : ∀ p, Sized c p → 2*spread c p ≤ factor k (total p)
  scaling : ∀ p, Sized c p →
    2*(maintenance c p:ℝ) + scalar δ c p * buffer c p ≤ unit δ k p

omit v in
theorem adequate (c : ℕ) : ∃ j, ∀ k, j ≤ k → Cover δ c k := by
  obtain ⟨j,v⟩ := (Poly.all (δ:=δ) (c:=c)).bound
  refine ⟨j,fun k h => ⟨fun p e => by have := v k h p e;omega,?_⟩⟩
  intro p e
  have a : 1 ≤ (rank p:ℝ)^δ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr e.positive) t.le
  let r := (rank p:ℝ)^δ
  have l : 2*maintenance c p + ceiling δ c p * buffer c p ≤ factor k (total p) := by
    have := v k h p e;omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (zero_le_one.trans a))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,add_mul]
  apply add_le_add (le_mul_of_one_le_right (by positivity) a)
  exact (mul_le_mul_of_nonneg_right (scale_bound e t) (Nat.cast_nonneg _)).trans_eq
    (mul_right_comm ..)

end Parameters
end NR15.Flag.Aux.Epoch
