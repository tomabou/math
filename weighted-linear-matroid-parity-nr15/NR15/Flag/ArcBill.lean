import NR15.Flag.ArcPaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
noncomputable section
namespace NR15.Canvas.Arc
open NR53 NR53.Nested NR53.Nested.Grove Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r l d : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F} {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
  {H : ι → ℕ} {u : Ids}

def bill (δ : ℝ) (n h l : ℕ) : ℝ :=
  2*((h*h:ℕ):ℝ)*n + ((l+2*h:ℕ):ℝ)^(5/4+δ) * (3*n*((logFactor n:ℝ)+1))

theorem control {δ : ℝ} (v : Size w n h h) (m : #w.live ≤ l) (e : 0 < δ) :
    invoice (9/4+δ) w h ≤ bill δ n h l := by
  have u : w.width ≤ n := by
    have := v.breadth
    unfold Grove.breadth at this
    omega
  have t : (w.mass:ℝ) ≤ n := Nat.cast_le.mpr (v.mass.trans v.cap)
  have g : 2*(w.mass:ℝ)+w.width ≤ 3*(n:ℝ) := by
    linarith only [t,show (w.width:ℝ) ≤ n from Nat.cast_le.mpr u]
  have p : (w.mass:ℝ)*w.breadth ≤ ((h*h:ℕ):ℝ)*n :=
    mul_le_mul (Nat.cast_le.mpr v.mass) (Nat.cast_le.mpr v.breadth)
      (by positivity) (by positivity)
  have a : w.overhead ≤ ((h*h:ℕ):ℝ)*n := by simpa only [Nat.cast_mul] using v.area
  have b : (reach w h:ℝ)^((9/4+δ)-1) ≤ ((l+2*h:ℕ):ℝ)^(5/4+δ) := by
    rw [show (9:ℝ)/4+δ-1=5/4+δ by ring]
    exact Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.add_le_add m le_rfl))
      (by positivity)
  have r : (logFactor w.width:ℝ) ≤ logFactor n := Nat.cast_le.mpr (logFactor_mono u)
  unfold invoice solveCost rate bill
  calc
    _ = (w.mass:ℝ)*w.breadth + w.overhead + (reach w h:ℝ)^((9/4+δ)-1) *
        ((2*w.mass+w.width:ℝ)*((logFactor w.width:ℝ)+1)) := by ring
    _ ≤ ((h*h:ℕ):ℝ)*n + ((h*h:ℕ):ℝ)*n + ((l+2*h:ℕ):ℝ)^(5/4+δ) *
        (3*n*((logFactor n:ℝ)+1)) := by gcongr
    _ = _ := by ring

end NR15.Canvas.Arc

