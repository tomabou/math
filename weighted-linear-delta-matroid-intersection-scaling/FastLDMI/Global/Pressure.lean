import FastLDMI.Global.Travel

/-! # Height control and charging the high forest -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

def level (M : ℕ) (U : Store (Axes T I) K) :=
  univ.sup (fun i => (Meter.above M univ U i).toNat)

def pressure (M : ℕ) (l : Finset T) (U : Store (Axes T I) K) :=
  if 128*M < l.card then M*level M U else 0

theorem cap_level (M : ℕ) (U : Store (Axes T I) K) :
    Meter.Cap M univ U (level M U) := by
  intro i hi
  have a : (Meter.above M univ U i).toNat ≤ level M U :=
    Finset.le_sup (f:=fun j => (Meter.above M univ U j).toNat) hi
  omega

variable {l l' : Finset T}

theorem level_le {b : ℕ} (h : Meter.Cap M univ U b) : level M U ≤ b :=
  Finset.sup_le fun i a => by have := h i a; omega

theorem Shift.add {q : ℕ} (h : Shift M U U' q) : level M U' ≤ level M U + q := by
  apply level_le
  intro i hi
  have w := h i hi i hi
  rw [Meter.top_height M U' hi,Meter.top_height M U hi] at w
  rw [Nat.cast_add]
  exact w.trans (add_le_add_left (cap_level M U i hi) _)

theorem Shift.grow {q : ℕ} (h : Shift M U U' q) (s : l'.card ≤ l.card) :
    pressure M l' U' ≤ pressure M l U + q*M := by
  unfold pressure
  split
  · rename_i a
    rw [if_pos (lt_of_lt_of_le a s),Nat.mul_comm q,← Nat.mul_add]
    exact Nat.mul_le_mul_left _ h.add
  exact Nat.zero_le _

theorem Shift.drop (h : Shift M U U' 0) (s : l'.card ≤ l.card) :
    pressure M l' U' ≤ pressure M l U := by
  simpa using Shift.grow (q:=0) h s

theorem pressure_low (a : l.card ≤ 128*M) (U : Store (Axes T I) K) :
    pressure M l U = 0 := if_neg (not_lt.mpr a)

theorem bounded (a : 128*M < l.card) (p : 0 < M) (z : N ≤ M^2)
    (w : 2048*(quota N+1) ≤ R)
    (h : pressure M l U ≤ 2*budget N (quota N)) :
    Bounded M R U := by
  rw [pressure,if_pos a] at h
  have b : M*level M U ≤ M*(R*M) := calc
    _ ≤ 2048*(quota N+1)*N := h.trans (by unfold budget; exact le_of_eq (by ring))
    _ ≤ R*(M^2) := Nat.mul_le_mul w z
    _ = _ := by ring
  intro i hi
  have d := cap_level M U i hi
  have s := Nat.le_of_mul_le_mul_left b p
  omega

def coeff (R : ℕ) := 4*(1+2*(R+1))+1

def meterRate (R τ : ℕ) := τ*coeff R*(R+2)

theorem rate_le (a : Fintype.card (Axes T I) ≤ N) (z : M^2 ≤ 4*N) (R : ℕ) :
    Meter.rate (M^2) R (univ : Finset (Axes T I)) ≤ (coeff R*N*N : ℕ) := by
  let C : Finset (Axes T I) := univ
  have e : (C.card:ℤ) ≤ N := by exact Int.ofNat_le.mpr (by simpa only [C,card_univ] using a)
  have m := Int.ofNat_le.mpr z
  have r : ((M^2 : ℕ):ℤ)*Meter.heightRate R C + C.card ≤ (coeff R*N : ℕ) := calc
    _ ≤ ((M^2 : ℕ):ℤ)*(1+2*((R:ℤ)+1)) + C.card :=
      add_le_add_left (mul_le_mul_of_nonneg_left (Meter.heightRate_le R C) (by positivity)) _
    _ ≤ ((4*N:ℕ):ℤ)*(1+2*((R:ℤ)+1)) + N :=
      add_le_add (mul_le_mul_of_nonneg_right m (by positivity)) e
    _ = _ := by unfold coeff; push_cast; ring
  rw [Nat.cast_mul,Nat.cast_mul,mul_comm _ (N:ℤ)]
  exact le_trans (mul_le_mul_of_nonneg_left r (Int.ofNat_nonneg _))
    (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right e (by positivity))

theorem charge_start (a : Fintype.card (Axes T I) ≤ N) (z : M^2 ≤ 4*N)
    (h : Bounded M R U) : charge M R τ U ≤ meterRate R τ*N*M*N := by
  have w : (Meter.value M (M^2) R univ U).toNat ≤ coeff R*N*N*(R*M) := by
    apply Int.toNat_le.mpr
    rw [Nat.cast_mul]
    exact (Meter.value_le h _ _).trans
      (mul_le_mul_of_nonneg_right (rate_le a z R) (by positivity))
  exact (Nat.mul_le_mul_left τ w).trans (by unfold meterRate; ring_nf; omega)

theorem Shift.charge_le (a : Fintype.card (Axes T I) ≤ N) (z : M^2 ≤ 4*N)
    (s : N ≤ M^2) (h : Shift M U U' 2) :
    charge M R τ U' ≤ charge M R τ U + meterRate R τ*N*M*M := by
  have e := Meter.credit_nonneg (M^2) R (by decide : (0:ℤ) ≤ 2) h
  have b := rate_le a z R
  unfold Meter.credit at e
  have w : (Meter.energy (M^2) R univ (Meter.top M univ U')).toNat ≤
      (Meter.energy (M^2) R univ (Meter.top M univ U)).toNat + 2*(coeff R*N*N) := by omega
  have j : 2*(coeff R*N*N) ≤ 2*(coeff R*N*M^2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s)
  unfold charge
  apply (Nat.mul_le_mul_left τ (w.trans (Nat.add_le_add_left j _))).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (by unfold meterRate; ring_nf; omega) _

end
end FastLDMI.Global
