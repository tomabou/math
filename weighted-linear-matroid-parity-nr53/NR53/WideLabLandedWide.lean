import NR53.WagtailMoveData
import NR53.WideLabSurveyStock
import NR53.PeelTraverse
import NR53.RibbonGroups

/-! Compaction does not reintroduce a two-axis positive node. The selected price session keeps every old scope and the address map covers these scopes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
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

open Phys Reduce Peel Spin.Fold Postorder
variable {e : Fin α.1.1 ↪ Fin x.width} {φ : Fin α.1.1 → Fin α.1.1}
    {a : Upper (Fin α.1.1)} {Q : FamilyOut F (Fin α.1.1)}
    {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
    {f : Fin α.1.1 → Fin α.1.1} {D : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
    {π' : Fin x.width → ℤ} {s' : Fin x.width → Bool}
    {M : Mem (Pile F)} {d m N : ℕ}

theorem Repacked.zone_at (u : Repacked x α c ρ' π' q s' A₁ C e φ a Q G f D)
    {k : ℕ} (h : k < x.old.1) (i : Fin α.1.1) :
    i ∈ Peel.zone α.1.1 (x.packAt α).archive k ↔
      e i ∈ Peel.zone x.width x.job.1 k := by
  change ((x.packAt α).archive.2.1.2 k).2.2.2.2 i.val = true ↔
    (x.job.flags k).2.2.2.2 (e i).val = true
  simp only [Shrink.archive,tab_in _ _ (show k < (x.packAt α).count from h)]
  change tab false α.1.1 (fun j => (x.job.newFlags k).2.2.2.2 (α.2.1 j)) i.val = true ↔ _
  have eq : α.2.1 i.val = (e i).val := u.layout.label i
  simp only [tab_in _ _ i.isLt,eq,Postorder.Job.newFlags,
    tab_in _ _ (show k < x.job.count from h)]
  change (x.job.actions k).1 (e i).val = true ↔ _
  simp only [Postorder.Job.actions,tab_in _ _ (show k < x.job.count from h)]

theorem Repacked.wide (u : Repacked x α c ρ' π' q s' A₁ C e φ a Q G f D)
    (g : Ready x r c root ρ π p s P₀ A₀ A Δ W) (v : Stock x s M d m N) :
    Peel.Wide α.1.1 (x.packAt α).archive ∧ (x.packAt α).count ≤ 100*N := by
  refine ⟨?_,v.linear⟩
  obtain ⟨L,xs,w,_,h⟩ := v.compact
  have broad : Peel.Wide x.width x.job.1 := by
    unfold Peel.Wide
    rw [w.1]
    exact reads_wide w.2 (fun t y => h _ (List.mem_map_of_mem y))
  have z := g.tape.taped.span
  rw [zero_add,← g.length] at z
  rintro k hb ⟨i,j,t⟩
  apply broad k hb
  refine ⟨e i,e j,?_⟩
  ext a
  constructor
  · intro r
    obtain ⟨a,rfl⟩ := u.zone (z.inside k (Nat.zero_le _) hb _ r)
    rw [← u.zone_at hb,t] at r
    exact Or.imp (congrArg e) (congrArg e) r
  rintro (rfl|rfl)
  · rw [← u.zone_at hb,t];exact .inl rfl
  rw [← u.zone_at hb,t];exact .inr rfl

end NR53.Branched.UpperFile.Wave
