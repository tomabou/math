import FastLDMI.Global.Cache.Compact

/-! # Uniform scalar multipliers in one dimension -/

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


def rate (q : Arithmetic ε) (N : ℕ) :=
  Tape.premium (fuel q N) (fan N+150) (2*pad N) (bits N)

def volume (N : ℕ) := (bands (bits N)).card

def impulse (N : ℕ) :=
  volume N * ((pad N)^2*(12*(12*fan N+10)))

def levy (q : Arithmetic ε) (N : ℕ) := 2*rate q N*impulse N

def baseTax (q : Arithmetic ε) (N : ℕ) :=
  (2*rate q N*(volume N*((pad N)^3*12))) * pad N + levy q N * 4

theorem rate_series (q : Arithmetic ε) : Series (rate q) ε := by
  have m := fan_series.constant 150
  have r := pad_series.factor 2
  have d := Series.logarithm.constant 1
  have a := ((fuel_series q).factor 50000).right (m.left (r.constant 11))
  have b := ((a.constant 1).factor 100).right (r.constant 1)
  have t := (b.together ((m.factor 300).extend q.valid.positive.le)).constant 1000
  have f := ((t.constant 1).factor 300).right d
  have u := ((t.factor 20).right d).initial 1000
  exact (((u.factor 2).right d).together (f.factor 2)).constant 50

theorem volume_series : Series volume 0 :=
  Series.logarithm.mono (fun _ _ => bands_len _)

theorem impulse_series : Series impulse 0 :=
  volume_series.left ((pad_series.logPow 2).left
    (((fan_series.factor 12).constant 10).factor 12))

theorem levy_series (q : Arithmetic ε) : Series (levy q) ε :=
  ((rate_series q).factor 2).right impulse_series

theorem baseTax_series (q : Arithmetic ε) : Series (baseTax q) ε :=
  ((((rate_series q).factor 2).right
    (volume_series.left ((pad_series.logPow 3).right (Series.fixed 12)))).right pad_series).together
    ((levy_series q).right (Series.fixed 4))

theorem levy_eq (q : Arithmetic ε) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u d₀) : (rig q K h).levy = levy q N := rfl

end SizePlan

end
end FastLDMI.Global.Cache
