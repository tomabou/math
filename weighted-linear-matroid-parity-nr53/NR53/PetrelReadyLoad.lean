import NR53.OrielPicked
import NR53.WideLabUpperWaveSizes
import NR53.PetrelKeysIndex
import NR53.PetrelMaskLost

/-! Construct both renewal masks directly from a physical solver readout. -/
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

def attach (x : Wave F) (m n : ℕ) (d : Addr) (l : Answer) (v : Recovery.Extract.Readout F) : Wave F :=
  (x.1,x.2.1,Mark.live (route m x.width d x.owner) v.1.2.2.2,
    Mark.units n d.2.2 l v.2)

end NR53.Branched.UpperFile.Wave
