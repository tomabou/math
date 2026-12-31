import NR53.MerlinTagBoth
import NR53.PetrelStepFeed

/-! The physical pivot bounds the number of all selected tags whether or not this interval uses an exceptional restart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
open NR53.Branched.Rescan.Period
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
variable {J : Finset (Fin x.width)} {δ : ℝ}

open Rescan.Period.Mark Ordinary Recovery.Extract Substitute.Pool
variable {I : Type*} {T : I → ℝ} {m n : ℕ} {d : Addr} {l : Answer}
  {v : Recovery.Extract.Readout F} {e : ↥(chosen n l.2) → Fin x.width}
open Wedge.Recover
variable {U G : Type} {D : Skew.Family F (Fin x.width) U} {R : Hubs D G} {S : Set G}
  {t₁ : Rescan.Period.Palette x.width m} {k : ℕ} {task : NR53.Interval.Request F}
  {Q : G → Tagged F (Fin x.width) (Fin (m+x.width))} {σ : Fin x.width → ℤ}
variable {r₀ : ℕ} {L : Selection r₀} {a : Layout m L x.width}

theorem Requesting.labels
    (y : Requesting (x.attach m n d l v) r c root ρ π p s P₀ A₀ A
      (chosenSet x m d v) J) (loc : Names a d) :
    usedLabels (m+x.width) v.1 ≤ 6 * Fintype.card {i // s i = true} := by
  obtain ⟨_,_,_,_,g,t,u,z⟩ := y.chosen
  obtain ⟨_,Z,mk,len,h⟩ := capacity y.ready g t u z
  have b : usedLabels (m+x.width) v.1 ≤ 2*Z.length :=
    Mark.labels_le loc (u:=x.owner) (root:=root)
      y.ready.names (fun i f => (mk i).mpr ⟨y.ready.contained f,f⟩)
  have l₀ : (Flip.build (x.attach m n d l v).flipArg).2.1.1 ≤
      (x.attach m n d l v).height := le_max_left _ _
  rw [len] at l₀
  have h' : (x.attach m n d l v).height ≤ 3 * Fintype.card {i // s i = true} := h
  omega

end NR53.Branched.UpperFile.Wave
