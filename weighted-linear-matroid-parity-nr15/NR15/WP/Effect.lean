import NR15.WP.Test

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Measure

variable {arg : Args F X} {y₀ : Answer F}

variable {z₀ : Test F X}

def changed (v : Sensor F X) (z : Test F X) :=
  difference v (plan (z,scale v z))

theorem Ready.change (v : Ready sens z₀ R V γ rows mn mx s i a b β η)
    (h : both z₀ = true) :
    Data (changed sens z₀) (crop mn mx (secondVal (large sens z₀) a b)) := by
  unfold changed plan
  dsimp only
  rw [v.panel]
  have q := v.bonly
  rw [← (v.same h).1] at q
  exact difference_spec v.window (v.aonly.trim _) q v.initial v.bread

theorem Ready.big (v : Ready sens z₀ R V γ rows mn mx s i a b β η)
    (h : both z₀ = true) :
    Decision R V mn a b (large sens z₀) := by
  obtain ⟨_,t,l,w,_⟩ := v.same h
  have y := v.peak
  rw [l] at y
  have d := (v.change h).endAt
    (((v.aonly.trim _).minus (by rw [(v.same h).1]; exact v.bonly) (scale sens z₀)).1)
  change RankTest R V mn b (cap (keep z₀) a - scale sens z₀ • b)
    (decide (hi (changed sens z₀) ≠ 0)) (top z₀-1)
  change EndAt _ (cap (keep z₀) a - scale sens z₀ • b) _ at d
  rw [w] at d ⊢
  exact ratio y (v.ashort.cap _) v.bmax v.bshort v.window.sub t d

theorem Ready.decide (v : Ready sens z₀ R V γ rows mn mx s i a b β η) :
    Decision R V mn a b (select sens z₀) := by
  rw [select];split
  · exact v.big (by assumption)
  exact v.small (by assumption)

theorem Ready.main (v : Ready sens z₀ R V γ rows mn mx s i a b β η) :
    (coeff (select sens z₀) ≠ 0 ↔ both z₀ = true) ∧
    (both z₀ = true → β = η) ∧
    cut (select sens z₀) = max mn (found z₀) := by
  have e : keep z₀ = max mn (found z₀) := congrArg (fun x => max x _) v.level
  rw [select];split
  next h =>
    have z := v.same h
    exact ⟨iff_of_true z.2.2.2.2 h,fun _ => z.1,e⟩
  next h => exact ⟨iff_of_false (not_not.mpr rfl) h,fun y => False.elim (h y),e⟩

theorem Ready.child (v : Ready sens z₀ R V γ rows mn mx s i a b β η)
    (z : split (select sens z₀) = true) (r : reverse (select sens z₀) = false) :
    ShowAt (pane R mn mx) (readAt (sens.value (cur z₀).2.2.1) (child (select sens z₀)))
      (secondVal (select sens z₀) a b) := by
  obtain ⟨f,_⟩ := show Fork R V b (secondVal (select sens z₀) a b) (row (select sens z₀)) ∧
      mn ≤ row (select sens z₀) from by
    have q := v.decide
    rwa [Decision,ite_eq_right (by simp [r]),RankTest,ite_eq_left z] at q
  have j := short_drop f
  by_cases m : both z₀ = true
  · rw [select,ite_eq_left m] at j ⊢
    change ShowAt _ (readAt _ (raw (vec (changed sens z₀)) (row (large sens z₀)))) _
    rw [read_raw,(v.change m).cells]
    intro i s
    have y := (mem_pane.mp s).2
    rw [cap,crop_at y.1 y.2]
    split
    · rfl
    next k => exact (j _ (mem_pane.mp s).1 (le_of_not_gt k)).symm
  rw [select,ite_eq_right m]
  change ShowAt _ (readAt _ (Measure.initial z₀)) (residue (cap (keep z₀) a) b 0)
  rw [residue,zero_smul,sub_zero]
  exact v.initial

theorem Ready.pure (v : Ready sens z₀ R V γ rows mn mx s i a b β η) :
    Only R γ (secondVal (select sens z₀) a b) β := by
  unfold secondVal residue trim
  by_cases x : coeff (select sens z₀) = 0
  · rw [x,zero_smul,sub_zero]; exact v.aonly.trim _
  exact (v.aonly.trim _).minus (by rw [v.main.2.1 (v.main.1.mp x)];exact v.bonly) _

end Measure
end NR15.WP
