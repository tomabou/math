import FastLDMI.Global.Cache.Unit

/-! # Bounding the common overhead of a complete visit -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}



namespace SizePlan
open Delivery
variable {ε : ℝ} {q : Arithmetic ε} {w : Axis V} {d₀ : Label m i}


def lines (Z U : ℕ) :=
  (89+2000*Z) + U*(4*Z^2*((12*Z+11)*Z)) +
    (300*Z*(4*Z^2) + 1500*Z*Z*(Z+2))

theorem lines_series (q : Arithmetic ε) :
    Series (fun N => lines (pad N) (rate q N)) ε := by
  have p := pad_series
  have y := (p.logPow 2).factor 4
  have z := ((p.factor 12).constant 11).left p
  have u := (rate_series q).right (y.left z)
  have v := ((p.factor 300).left y).together
    (((p.factor 1500).left p).left (p.constant 2))
  exact ((((p.factor 2000).initial 89).extend q.valid.positive.le).together u).together
    (v.extend q.valid.positive.le)

theorem first {z l : ℕ} (p : 0 < N) (b : k ≤ N) (t : l ≤ z*N) :
    15+2*k*37 + 1000*l*(2*k) ≤ (89+2000*z)*N^2 := by
  have h₀ : 15+2*k*37 ≤ 89*N^2 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) N
    omega
  rw [Nat.add_mul]
  apply Nat.add_le_add h₀
  calc
    _ ≤ 1000*(z*N)*(2*N) := by gcongr
    _ = _ := by ring

theorem base_sq (z : ℕ) (h : M^2 ≤ 4*N) : (z*M)^2 ≤ 4*z^2*N := by
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

theorem second {Z U g s : ℕ} (h : M^2 ≤ 4*N) (b : k ≤ N)
    (t : g+1 ≤ Z) (w : s ≤ Z) :
    U*((Z*M)^2 * ((12*g+11)*(s*k))) ≤ U*(4*Z^2*((12*Z+11)*Z))*N^2 := by
  have r := base_sq Z h
  calc
    _ ≤ U*(4*Z^2*N*((12*Z+11)*(Z*N))) := by gcongr;omega
    _ = _ := by ring

theorem third {Z g l : ℕ} (h : M^2 ≤ 4*N) (b : k ≤ N)
    (t : g+1 ≤ Z) (w : l ≤ Z*M) :
    300*(g+1)*l*(l*k) ≤ 300*Z*(4*Z^2)*N^2 := by
  rw [← Nat.mul_assoc, Nat.mul_assoc (300*_), ← pow_two]
  have a := (Nat.pow_le_pow_left w 2).trans (base_sq Z h)
  calc
    _ ≤ 300*Z*(4*Z^2*N)*N := by gcongr
    _ = _ := by ring

theorem last {Z g s l : ℕ} (b : k ≤ N) (t : g+1 ≤ Z) (w : l ≤ Z*N) (s₀ : s ≤ Z) :
    1500*l*(g+1)*(s*k+2*k) ≤ 1500*Z*Z*(Z+2)*N^2 := by
  calc
    _ ≤ 1500*(Z*N)*Z*(Z*N+2*N) := by gcongr
    _ = _ := by ring

end SizePlan

end
end FastLDMI.Global.Cache
