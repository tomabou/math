import NR53.WideLabLandedWide
import NR53.WideLabSurveyEligible

/-! An output interval of a single upper reversal has no new rows after the first record. -/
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

open Postorder.Split

def KeepsRows (n r : ℕ) (κ : Replace.Packet F) (d : Table) :=
  ∀ k < d.1, ∀ j < len d k, ∀ i : Fin n, i.val < r →
    i ∈ Peel.zone n κ (Split.cut d k+(j+1)) → i ∈ Peel.zone n κ (Split.cut d k+j)

set_option maxHeartbeats 900000 in
theorem Repacked.keepsRows
    (u : Repacked x α c ρ' π' q (switched s (Z++W)) A₁ C e φ a Q G f D)
    (g : Ready x r c root ρ π p s P₀ A₀ A Δ W) (v : Eligible x M d Z) :
    KeepsRows α.1.1 (x.packAt α).rows (x.packAt α).archive x.notes := by
  have a := v.valid.result.1
  obtain ⟨_,_,w,_⟩ := v.valid.licensed
  obtain ⟨_,y⟩ := a.runs
  intro k b j h i t l
  have p₀ : Split.cut x.notes k + len x.notes k < x.old.1 := y.top b
  have v₀ : Split.cut x.notes k + (j+1) < x.old.1 := by omega
  have v₁ : Split.cut x.notes k + j < x.old.1 := by omega
  rw [u.zone_at v₀] at l
  rw [u.zone_at v₁]
  have f₀ := g.tape.taped.span
  rw [zero_add,← g.length] at f₀
  have m : e i ∈ c.zone := f₀.inside _ (Nat.zero_le _) v₀ _ l
  have n : e i ∉ W := fun p => g.outside _ p m
  by_cases b₀ : e i ∈ Z
  · have j₀ := y.flips k b (e i) ((w.readable.flip _).mpr b₀)
    exact (j₀ _ h.le).mpr ((j₀ _ h).mp l)
  apply a.marked.row k b j h (e i) l
  have eq := (u.layout.row i).mp t
  rw [switched,ite_eq_right (mt List.mem_append.mp (not_or.mpr ⟨b₀,n⟩))] at eq
  change signs (fun i : Fin x.width => x.board.2.1 i.val) (e i) = _
  simp [signs,g.values.color,eq]

end NR53.Branched.UpperFile.Wave
