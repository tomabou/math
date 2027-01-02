import NR15.Init.Funds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)


theorem no_vault (w : Stock M marks tips) (e : Installed J sens tips)
    (idx : Back.Index F) : Pass.vault J (book w e) (init J.cfg marks) idx = 0 := by
  refine sum_eq_zero fun i h => ?_
  have t := ((Front.Chief.equiv (first_fit w e)).mpr h).mem
  have l := (listed_iff.mp t).2
  rw [Pass.payback,Pass.spare,ite_eq_right (fun y => l.not_ge y.1),Nat.mul_zero]

theorem drawer_le (w : Stock M marks tips) (e : Installed J sens tips)
    (idx : Back.Index F) (T : Caps) :
    Pass.drawer J (book w e) T (init J.cfg marks) idx ≤ 513*cards J T + 8*deposits J T := by
  have v : Pass.holdings J (book w e) T (init J.cfg marks) M.tickets ≤ pool M T (score J) :=
    sum_le_sum_of_subset inter_subset_right
  have u : Pass.unused J (book w e) T ≤ pool M T (Pass.spareCost J) :=
    sum_le_sum_of_subset sdiff_subset
  unfold Pass.spareCost at u
  rw [pool_add,score_eq] at u
  rw [score_eq] at v
  rw [Pass.drawer,no_vault]
  change _ ≤ 256*cards J T + 4*deposits J T + cards J T at u
  omega

theorem quota_le (w : Stock M marks tips) (e : Installed J sens tips)
    (idx : Back.Index F) :
    64 * Back.quota J.cfg (book w e) idx * M.scale ≤ 64*fixedCost M := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Back.quota_max ..))

theorem budget_le (w : Stock M marks tips) (e : Installed J sens tips)
    (box : Station D Z Y) (p q : Atlas R V A) (T : Caps) (y : Y) :
    (layer J sens box).budget p q T (setup w e y) ≤ box.budget p q T y + overhead J T := by
  let idx := Back.emptyIndex F
  change box.budget p q T y + reserveHot J T ∅ + reserveHot J T ∅ +
    remainder J T (box.log y) + 64*Back.quota J.cfg (book w e) idx*M.scale +
    savings J T idx + Pass.outstanding J T idx + reserveHot J T ∅ +
    Pass.drawer J (book w e) T (init J.cfg marks) idx ≤ _
  have a := drawer_le w e idx T
  have b := reserve_le J T ∅
  have c := quota_le w e idx
  have d := savings_le J T idx
  have f := outstanding_le J T idx
  have g := remainder_le J T (box.log y)
  unfold overhead
  omega

end Wire
end NR15.WP
