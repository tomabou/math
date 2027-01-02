import NR15.Tier.XbPath
import NR53.LiningUnfold
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Watch
open NR53 NR53.Repair NR53.Phys Finset Front Wedge Skew Skew.Hubs
open NR53.Branched.Rescan.Period
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α a b : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s i j : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
  {h g v : Pile F} {k l r : ℕ}

open Classical
theorem prior (w : Stacked A z P₀) : pinOf z i = pinOf z j ↔ A.ofAxis i = A.ofAxis j := by
  unfold pinOf
  rw [w.root.data.hub,w.root.data.hub,Fin.val_inj]
  exact home_iff A i j

theorem next_split (w : Look A z P₀) :
    pinOf (hopBack z) j = pinOf (hopBack z) i ↔ j ∈ w.splitOf i := by
  rw [prior w.next]
  exact Subtype.ext_iff

theorem grown (w : Look A z P₀) (e : j ∈ w.groupOf i)
    (y : ¬w.opening (w.parts.ofAxis i)) :
    depthOf (hopBack z) j = depthOf z j +
      if w.guide.stage.level i = 2 ∧ ¬NR53.Front.Save.Fused w.guide (w.guide.toHead i) then 1 else 0 := by
  have g : w.guide.toHead j = w.guide.toHead i := e
  rw [depthOf,w.hold_stack y e,Look.stored,NR53.Front.Save.record,g]
  split
  next h => rw [ite_eq_right (fun a => a.2 h)]; rfl
  next h =>
    rw [NR53.Front.Save.update,w.group_level e]
    split
    next b => rw [ite_eq_left ⟨b,h⟩]; rfl
    next b => split_ifs <;> first | rfl | tauto

theorem removed (w : Look A z P₀) (e : j ∈ w.groupOf i)
    (y : w.opening (w.parts.ofAxis i)) : depthOf z j = depthOf (hopBack z) j + 1 := by
  have l : w.guide.stage.level j ≠ 2 := by rw [w.group_level e,w.shortening _ y];decide
  have b : 0 < depthOf z j := by
    rw [depthOf,← w.depth _ l]
    exact ((w.peel.valid _).popped y).points.exists_at _ e
  unfold depthOf
  rw [(w.unseal_data y e).2.2]
  exact (Nat.sub_add_cancel b).symm

theorem shared_shift (w : Look A z P₀) (e : j ∈ w.groupOf i) :
    Shifted z (hopBack z) i j := by
  by_cases y : w.opening (w.parts.ofAxis i)
  · have a := removed w (i:=i) (j:=i) rfl y
    have b := removed w e y
    refine ⟨by omega,fun _ => ?_,fun _ => by omega⟩
    rw [prior w.state]
    rw [(w.group_old (by rw [w.shortening i y];decide : w.guide.stage.level i ≠ 2)).1] at e
    exact Eq.symm e
  have a := grown w (i:=i) (j:=i) rfl y
  have b := grown w e y
  refine ⟨by omega,fun _ => by omega,fun _ => ?_⟩
  exact ((next_split w).mpr (by rwa [(w.hold_part y).1])).symm

end NR15.Watch
