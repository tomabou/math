import Rank2.Prime.ChordMove

/-! A word with nonzero common scale has identically zero transfer. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Chord
open scoped Classical
variable {m : ℕ} {K : Type} [Field K] {w : Fin m × Bool → ℕ}
    {E : Fin m → Fin m → Prop} {r d x v y : Fin m → K} {c : K}
    {i j k l : Fin m} {W : Cells m K}

theorem lift_table (w : Fin m × Bool → ℕ) (r d : Fin m → K) (c : K) :
    Lift (table w r d c) =
      table w (liftHom m K ∘ r) (liftHom m K ∘ d) (liftHom m K c) := by
  funext i j
  have map_early (p q : ℕ) : liftHom m K (earlier K p q) =
      earlier (FunctionField m K) p q := by
    unfold earlier
    split <;> simp
  ext p q
  by_cases h : i = j
  · subst j
    fin_cases p <;> fin_cases q <;> simp [Lift,Pulse.lift,diag,cell]
  fin_cases p <;> fin_cases q <;>
    simp [Lift,Pulse.lift,table,h,cell,arc,late,map_early]

theorem sound (hw : Naji.Word E w) (r d : Fin m → K) (hc : c ≠ 0) :
    Sound (table w r d c) := by
  apply sound_of_fits
  intro v y hu
  rw [lift_table] at hu
  apply cancel hw ((map_ne_zero_iff (liftHom m K) (liftHom m K).injective).mpr hc) hu (fun i => Symbol.ne i (d i))
  intro i
  simpa only [map_add,Function.comp_apply] using Symbol.ne i (d i+r i)

end Chord

end Rank2.Prime
