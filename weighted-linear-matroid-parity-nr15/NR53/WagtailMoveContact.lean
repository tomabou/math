import NR53.WagtailMoveData
import NR53.WideLabSurveySound

/-! All records are pulled along the address embedding after deleting both old singleton and partner axes. -/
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

theorem Next.repacked (g : Next x c root ρ π q s P₁ A₁ C H)
    (scope : ∀ i ∉ c.zone, root i = i)
    {e : Fin α.1.1 ↪ Fin x.width} (z : Assign α e s)
    (m : c.zone ⊆ Set.range e)
    (hidden : ∀ i : Fin x.width, x.cut i.val = true ↔ i ∈ c.hidden) :
    ∃ φ a Q G f T, Repacked x α c root π q s A₁ C e φ a Q G f T := by
  have loc (i : Fin α.1.1) : ∃ j, e j = root (e i) := by
    by_cases l : e i ∈ c.zone
    · exact m (g.labels.inside g.display.clean.build l)
    rw [scope _ l]
    exact ⟨i,rfl⟩
  choose φ h using loc
  have k (i : Fin α.1.1) : x.keysAt α i.val = (φ i).val := by
    rw [keysAt,tab_in _ _ i.isLt,z.label,g.names,← h]
    exact z.pos _
  have d (i) : φ (φ i) = φ i := e.injective (by rw [h,h,g.fixed])
  have y (i) (r : e i ∈ c.hidden) : e (φ i) = ρ (e i) :=
    (h i).trans (Refill.same_hidden g.labels r)
  have t := g.tape
  have v := g.leaves
  rw [← g.fees] at t v
  obtain ⟨a,Q,G,f,T,j⟩ := rebuild (x:=(x.packAt α)) z g.clear m t g.length
    g.display.cross rfl y h k g.labels v
  have r : signs s ∘ e = tones α.1.1 (x.packAt α).rows := by
    change signs (s ∘ e) = _
    rw [Assign.rows_first (x:=x.packAt α) z]; rfl
  have valid := Crop.legal e g.display.legal
  have same := j.frame.uniform g.uniform
  have stay := j.frame.lasting g.lasting m y
  rw [r] at valid same stay
  refine ⟨φ,a,Q,G,f,T,z,m,h,k,d,?_,?_,j,
    ⟨j.stays.clean,valid,j.frame.full.blank g.display.cross⟩,same,stay,?_⟩
  · intro i
    rw [virtualAt,tab_in _ _ i.isLt,z.label,hidden,j.frame.hidden]
  · exact (Assign.fees (x:=(x.packAt α)) z).trans (congrArg (fun h => h ∘ e) g.fees)
  · have l := Assign.board (x:=(x.packAt α)) z g.clear
    rw [Assign.rows_first (x:=x.packAt α) z] at l
    rw [j.physical]
    exact l

/-! Sparse contact reconstruction remains valid after removing the dormant partners. -/
section
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
variable (u : Repacked x α c root π q s A₁ C e φ a Q G f T)

def cooledAt (x : Wave F) (α : Addresses) : Refill.File F :=
  (((file (x.packAt α) (x.keysAt α)).1.1,Runs.build (x.packAt α).order x.notes),x.keysAt α)

include u

theorem Repacked.admissible (g : Eligible x M D Z) :
    Runs.Valid (x.packAt α).order x.notes := by
  have v : Restart.Divided (x.packAt α) x.notes := survey_blocks g.valid
  have t := u.print.stays.taped
  have r : (x.packAt α).count = a.nodes := u.print.count
  refine ⟨v.reindex,?_,?_,?_,u.layout.bound,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=a.zone)
    have b := t.span
    rw [zero_add,← r] at b
    exact b
  · intro i b
    exact tab_in 0 id b
  · intro i b
    exact tab_in 0 id b
  · intro i b e
    change i < (x.packAt α).rows
    change tab false (x.packAt α).width (fun i => decide (i < (x.packAt α).rows)) i = true at e
    rw [tab_in _ _ (show i < (x.packAt α).width from b),decide_eq_true_eq] at e
    exact e
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o) (by rw [zero_add,← r];exact b)
  change (x.packAt α).order.pin o = j.val at f
  change rectangle (x.packAt α).count α.1.1 (x.packAt α).archive.2.2 o j.val = 1 at hj
  rw [rectangle_in _ (show o < (x.packAt α).count from b) j.isLt] at hj
  change (x.packAt α).archive.2.2 o ((x.packAt α).order.pin o) = 1
  rwa [f]

theorem Repacked.sound (g : Eligible x M D Z) :
    Runs.Short.Sound (x.packAt α) x.notes x.mapAt := by
  refine ⟨u.admissible g,?_,survey_correct_spots g.valid⟩
  intro i h
  let j : Fin α.1.1 := ⟨i,h⟩
  have r : (x.packAt α).label i = (e j).val := u.layout.label j
  rw [r]
  exact ⟨(e j).isLt,u.layout.pos j⟩

end

end NR53.Branched.UpperFile.Wave
