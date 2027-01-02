import NR53.WideLabLedgerCrop
import NR53.WagtailMoveData

/-! D.2 physical transition from the actual wave answer. The postexchange embedding is composed with the period's accumulated one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  {g : Fin α.1.1 ↪ Fin x.width} {φ : Fin α.1.1 → Fin α.1.1} {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {J : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {f : Fin α.1.1 → Fin α.1.1} {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}

def order (v : Log F) (α : Addresses) (u : Wave.Output F) : Order F := ((v,α),u.2)

set_option maxHeartbeats 1000000 in
theorem update_wave (d : Stored v e B D k) (h : Synced e B D c ρ π (signs s))
    (u : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ'
      π p (signs s) A₀ A w b t Z W q P₁ A₁ C H)
    (y : Next x c root ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H)
    (z : Repacked x α c root (twist (Z++W) π) q (switched s (Z++W)) A₁ C g φ a Q J f T)
    (r : ∀ i ∈ W, i ∉ c.zone) :
    ∃ D', Stored (order v α x.answer).run (g.trans e) B D' (k+1) ∧
      Synced (g.trans e) B D' a φ (leafFees α.1.1 (x.packAt α).table)
        (tones α.1.1 (x.packAt α).rows) ∧ Change e B D D' H Z := by
  refine Stored.exchange (o:=order v α x.answer) d h
    (fun _ _ l => l.positive y.display.clean.build) u.reversal.changes r
    u.reversal.residue.legal ?_ y.correction z.layout z.print.frame z.zone ?_
  · intro i l
    exact (y.names i).trans (congrArg Fin.val (Refill.same_hidden y.labels l))
  intro i l
  refine ⟨(z.label i).trans (Refill.same_hidden y.labels (z.print.frame.hidden.mp l)),
    congrFun z.fees i,?_⟩
  rw [← orientation]
  have b : switched s (Z++W) ∘ g = rowBits α.1.1 (x.packAt α).rows :=
    Assign.rows_first (x:=x.packAt α) z.layout
  change signs (rowBits _ _) _ = signs (switched s (Z++W) ∘ g) _
  rw [b]

theorem wave_charges (d : Stored v e B D k)
    (z : Assign α g s) :
    let o := order v α x.answer
    (o.prior.route.1:ℝ) ≤ allowance n k ∧
      (o.1.2.1.1:ℝ) ≤ allowance n k ∧ o.work ≤ allowance n k :=
  Stored.charges (o:=order v α x.answer) d z

end NR53.Wedge.Spin.Deferred.Ledger
