import NR15.Root.HighFire
import NR15.Flag.Tariff

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]

variable {t : Stage F} {x : Digit.Frame F} {G : Parts t x} {f : Fin (width t x) → ℕ}
    {s : Search.Labels} {K : Grid F} {p : Mouth.Scale}
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read x))
local notation "A" => t.array.matrix

def fee (δ : ℝ) (t : Stage F) (x : Digit.Frame F) :=
  Consent.invoice δ t x (window t x) 1 * (32 * logFactor (2*Digit.width x) : ℝ)

variable {δ : ℝ}

theorem invoice : Consent.invoice δ t x (window t x) 1 ≤ fee δ t x :=
  le_mul_of_one_le_right
    ((readyWork id).budget.nonneg (Consent.job t x) |>.trans (Window.work_le ..))
    (one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr (logFactor_pos _)))

theorem area : Consent.cost t x * (32 * logFactor (2*Digit.width x) : ℝ) ≤ fee δ t x :=
  mul_le_mul_of_nonneg_right (Window.work_le ..) (by positivity)

theorem work_le : Consent.cost t x ≤ fee δ t x := (Window.work_le ..).trans invoice

theorem one : 1 ≤ fee δ t x := ((readyWork id).budget (Consent.job t x)).trans work_le

theorem square {I : Type*} (T : I → Stage F) (X : I → Digit.Frame F) :
    Square (fun i => spanTree (Consent.job (T i) (X i)).1) (fun i => fee δ (T i) (X i)) :=
  ⟨(readyWork (fun i => Consent.job (T i) (X i))).pos,fun i =>
    ((readyWork (fun i => Consent.job (T i) (X i))).area i).trans work_le⟩

theorem work :
    (Digit.width x + 1 : ℝ) * (Digit.height x + 1 : ℝ) +
    (Digit.width x + 1 : ℝ) * (t.rows + 1 : ℝ) ≤ Consent.cost t x := by
  have q : 0 ≤ ((spanTree (Consent.job t x).1 : ℝ)*(spanTree (Consent.job t x).1:ℝ)+t.pairs) := by positivity
  exact le_add_of_nonneg_left q

theorem tab_bounds :
    (Digit.width x:ℝ) ≤ fee δ t x ∧
    (Digit.height x:ℝ) ≤ fee δ t x ∧
    (Digit.height x:ℝ)*Digit.width x ≤ fee δ t x ∧
    (Digit.width x:ℝ)*(t.rows+1:ℝ) ≤ fee δ t x ∧
    (t.rows:ℝ) ≤ fee δ t x := by
  have l := (work (t:=t) (x:=x)).trans (work_le (δ:=δ))
  have u := Nat.cast_nonneg (α:=ℝ) (Digit.width x)
  have v := Nat.cast_nonneg (α:=ℝ) (Digit.height x)
  have z := Nat.cast_nonneg (α:=ℝ) t.rows
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem search_time : (Lines.bound (core t x K):ℝ) ≤ fee δ t x := by
  apply le_trans _ area
  change (( (2 + Digit.width x * (6 + 2*Digit.height x))*logFactor (2*Digit.width x) : ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  have u := Nat.cast_nonneg (α:=ℝ) (Digit.width x)
  have v := Nat.cast_nonneg (α:=ℝ) (Digit.height x)
  have z := Nat.cast_nonneg (α:=ℝ) t.rows
  nlinarith [work (x:=x) (t:=t)]

end Glide
end NR15.Root.High
