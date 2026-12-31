import NR53.WideLabUpperWaveMove

/-! Compaction of a wave with a supplied address list. All axes inside the upper forest must be retained. -/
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

def packAt (x : Wave F) (α : Addresses) : Shrink F := (α,x.answer.1)
def keysAt (x : Wave F) (α : Addresses) :=
  tab 0 α.1.1 (fun i => α.2.2 (x.answer.2.1 (α.2.1 i)))
def virtualAt (x : Wave F) (α : Addresses) :=
  tab false α.1.1 (fun i => x.cut (α.2.1 i))

structure Repacked (x : Wave F) (α : Addresses) (c : Upper (Fin x.width)) (root : Fin x.width → Fin x.width)
    (π q : Fin x.width → ℤ) (s : Fin x.width → Bool)
    (A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F))
    (C : Form F (Fin x.width → F))
    (e : Fin α.1.1 ↪ Fin x.width) (φ : Fin α.1.1 → Fin α.1.1) (a : Upper (Fin α.1.1))
    (Q : FamilyOut F (Fin α.1.1))
    (G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F))
    (f : Fin α.1.1 → Fin α.1.1) (T : Fin α.1.1 → FamilyOut F (Fin α.1.1)) : Prop where
  layout : Assign (x.packAt α).1 e s
  zone : c.zone ⊆ Set.range e
  label : ∀ i, e (φ i) = root (e i)
  key : ∀ i : Fin α.1.1, (x.keysAt α) i.val = (φ i).val
  fixed : ∀ i, φ (φ i) = φ i
  mask : ∀ i : Fin α.1.1, (x.virtualAt α) i.val = true ↔ i ∈ a.hidden
  fees : leafFees α.1.1 (x.packAt α).table = π ∘ e
  print : Printed (x.packAt α) (x.keysAt α) e c φ φ q A₁ C (Spin.physical (forestForm C A₁)) a Q G f T
  shown : Upper.Display true a φ (leafFees α.1.1 (x.packAt α).table) (q ∘ e) (tones α.1.1 (x.packAt α).rows)
    Q G (C.pull (incl F e))
  uniform : a.uniform (tones α.1.1 (x.packAt α).rows)
  lasting : a.Lasting φ (tones α.1.1 (x.packAt α).rows)
  encoded : Flip.Encodes (x.packAt α).table.1
    (Spin.physical (forestForm (C.pull (incl F e)) G)) (rowBits α.1.1 (x.packAt α).rows)

end NR53.Branched.UpperFile.Wave
