import NR53.InitLabPeriodStatusView
import NR53.WideLabSurveySound

/-! The priority proof only needs a projected assignment containing every displayed axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
open UpperFile UpperFile.Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Refill Spin.Crop Restitch

variable {e : Fin x.left ↪ Fin x.width} {φ f : Fin x.left → Fin x.left}
  {a : Upper (Fin x.left)}
  {Q : FamilyOut F (Fin x.left)}
  {G : Ext F (Fin x.left → F) ≃ₗ[F] Ext F (Fin x.left → F)}
  {T : Fin x.left → FamilyOut F (Fin x.left)}

variable {root' : Fin x.width → Fin x.width}

namespace Bound

theorem priority_of_slots {n : ℕ} {e : Fin n ↪ Fin x.width}
    {y : Refill.File F} (d : Wave.Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (sl : Slots e (x.job.next (Equiv.refl (Fin x.width))) (Refill.tag y n))
    (room : c.zone ⊆ Set.range e)
    (fees : ∀ i, y.table.2 i.val = twist (Z++W) π (e i))
    (ch : Chose Δ c.zone A₀ t) :
    Priority y n := by
  classical
  have u₀ : Upper.Attached x.job (Equiv.refl (Fin x.width)) r c ρ π p (signs s) P₀ A₀ A Δ := d.attached
  let f₀ :=  Equiv.refl (Fin x.width)
  have w₀ (i) (v : i ∈ c.zone) : i ∉ W := fun h => d.outside _ h v
  have showAt (o) (h : o < x.job.count) : Appears (x.job.session f₀) o c.zone :=
    shown_upper g.saved.taped (Nat.zero_le _) (by rwa [zero_add,← u₀.length])
  have m : Played (x.job.next f₀) c.zone (twist (Z++W) π) := by
    refine ⟨_,_,rfl,?_,showAt⟩
    intro i v
    erw [u₀.readable.initial c.zone i v]
    unfold twist
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    exact (show i ∈ Z++W ↔ i ∈ Δ from List.mem_append.trans ((or_iff_left (w₀ i v)).trans
      ((g.reversal.mask ch i).trans (and_iff_right v)))).symm
  exact m.transfer sl room (fun i _ => fees i)

end Bound

end NR53.Branched.Rescan.Period
