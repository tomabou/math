import NR15.Horizon.Prepare

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}

namespace Horizon
def cutAt (b : Board) (a : Meter) (j : ℕ) := if j = 0 then extent b else limit a (j-1)
def lengthAt (a : Meter) (j : ℕ) := if j = 0 then 0 else terms a (j-1)
def deck (t : Tape) (a : Meter) (j : ℕ) := strip t (lengthAt a j) (min j (tests t))
def part (b c : Board) (a : Meter) (j : ℕ) := crop c (cutAt b a j)
def tax (u : Spec) (t : Tape) := WP.volume (Gather.chargeAt t) (span u)
def space (u : Spec) := 8*tall u*tall u
def charge (u : Spec) (a : Meter) (i : ℕ) := min (quota u a i) (space u)
def credit (u : Spec) (a : Meter) (j : ℕ) := if j = 0 then 0 else charge u a (j-1)

structure Frame (u : Spec) (b c : Board) (D D' : Factors F) (t : Tape) (a : Meter) : Prop where
  valid : RawAdds b D c D'
  correct : Calibrated b c D' t a
  accurate : New.Accurate u c D'
  ready : Ready c D' t
  count : tests t ≤ tall u
  total : extent c + size t ≤ tall u

namespace Frame
variable (g : Frame u b c D D' t a₁) (r₁ : j ≤ tests t + 1)
include g r₁

theorem range : extent b ≤ cutAt b a₁ j ∧ cutAt b a₁ j ≤ extent c := by
  cases j
  · exact ⟨le_rfl,g.valid.extent_le⟩
  rename_i j
  simpa [cutAt] using g.correct.row j (by omega)

theorem target_le : lengthAt a₁ j ≤ size t := by
  cases j
  · exact Nat.zero_le _
  rename_i j
  simpa [lengthAt] using g.correct.target j (by omega)

theorem adds : RawAdds b D (part b c a₁ j) D' := Crop.adds g.valid
  (g.range r₁).1 (g.range r₁).2
theorem actual : New.Accurate u (part b c a₁ j) D' :=
  Crop.accurate g.accurate (g.valid.cut.le.trans (g.valid.sources_le.trans (g.range r₁).1))
    (g.range r₁).2
theorem fits : Ready (part b c a₁ j) D' (deck t a₁ j) := by
  apply Crop.ready g.ready (g.range r₁).2 (g.target_le r₁)
  intro i h
  obtain ⟨u₁,v⟩ := lt_min_iff.mp h
  rcases r₁.eq_or_lt with e|e
  · subst j
    simpa [lengthAt,g.correct.endAt] using g.ready.small _ v
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt u₁)
  simpa [lengthAt] using g.correct.trials j (by omega) i (by omega)

theorem same {i : ℕ} (p₀ : i < min j (tests t)) :
    Equivalent (part b c a₁ j) D' (deck t a₁ j) c D' t i := by
  apply Crop.same (g.range r₁).2
  obtain ⟨u₁,v⟩ := lt_min_iff.mp p₀
  rcases r₁.eq_or_lt with e|e
  · subst j;intro k h l
    simp only [cutAt,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,g.correct.last] at l
    exact (l.not_gt (row.mp h).1).elim
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt u₁)
  simpa [cutAt] using g.correct.support j (by omega) i (by omega)
end Frame
end Horizon

end NR15.Gate
