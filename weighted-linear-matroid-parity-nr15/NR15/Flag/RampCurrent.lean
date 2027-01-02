import NR15.Flag.RampKeep
import NR15.Flag.RampRecord
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}

variable {T₁ T₂ : ℕ → Station.Node F N} {D₁ D₂ : ℕ → Stroke F N}
    {T T' T'' : Tape F} {X : Mix.Shelf}


open Weave
namespace Preserve
variable (c : Preserve n T₀ T₁ D₀ D₁ T T')
include c

theorem lasts {d : Bool} (a₀ : o ≤ n) :
    Weave.Last (Station.Node.list ∘ T₀) d o i j ↔ Weave.Last (Station.Node.list ∘ T₁) d o i j := by
  by_cases w : i < o
  · simp only [Weave.Last,closed,Function.comp_apply,c.stage o a₀,c.stage i (w.le.trans a₀),
      c.stage (i+1) (w.trans_le a₀)]
  simp only [Weave.Last,w,false_and,or_false,Function.comp_apply,c.stage o a₀]

theorem current (a₀ : o ≤ n)
    (y : Course p q K J l n s uid T₀ D₀ T.2)
    (z : Course p q K J l t s uid T₁ D₁ T'.2) (m₀ : n ≤ t) :
    Moor.current s uid T₀ o = Moor.current s uid T₁ o := by
  unfold Moor.current Mix.localReg
  rw [c.stage o a₀]
  apply congrArg (fun h : Mix.Reg F N => Mix.physical s uid (T₁ o).chart ⊔ h)
  funext d j v
  apply propext
  have r : j ∈ saved (Station.Node.list ∘ T₀) d o ↔ j ∈ saved (Station.Node.list ∘ T₁) d o := by
    rw [mem_saved,mem_saved]
    constructor <;> rintro ⟨i,u,g⟩
    · exact ⟨i,u,by simpa only [Function.comp_apply,← c.stage i (u.trans a₀)] using g⟩
    exact ⟨i,u,by simpa only [Function.comp_apply,c.stage i (u.trans a₀)] using g⟩
  unfold Mix.cabinet
  by_cases g : j ∈ saved (Station.Node.list ∘ T₀) d o
  · obtain ⟨i,w,_⟩ := (y.sequence.flags d).final_at a₀ g
    have h : i ≤ o := w.elim (fun x => x.1.le) (fun x => x.1.le)
    rw [(y.sequence.flags d).archived (Y:=Station.Node.arms ∘ T₀) a₀ w,(z.sequence.flags d).archived (Y:=Station.Node.arms ∘ T₁) (a₀.trans m₀)
        ((c.lasts a₀).mp w), r]
    simp only [Function.comp_apply,c.stage i (h.trans a₀)]
  simp [g,mt r.mpr g]

theorem incoming (a₀ : t ≤ n) :
    Moor.incoming s uid T₀ D₀ o t = Moor.incoming s uid T₁ D₁ o t := by
  funext d j v
  apply propext
  constructor <;> rintro ⟨i,u,g,h⟩
  · exact ⟨i,u,g,by rw [← c.effect i (g.trans_le a₀),← c.stage i (g.le.trans a₀)];exact h⟩
  exact ⟨i,u,g,by rw [c.effect i (g.trans_le a₀),c.stage i (g.le.trans a₀)];exact h⟩

end Preserve
end NR15.Flag.Aux.Ramp
