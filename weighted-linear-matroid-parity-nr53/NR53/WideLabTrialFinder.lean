import NR53.WideLabTrialSeek
import NR53.WideLabHandWitness

/-! The stored forest on all virtual axes gives a physical location for every cut, even if other cuts start at different depths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d e t : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader

open Wedge.Spin
variable {ω : Replace.Packet F} {v₀ : Fin n → Fin n → F}

def originalArchive (n : ℕ) (a : Tables) (x : Cabinet F) :=
  orderTag n (Collect.extract (Roll.layer (keep a x)))

end Hidden
end NR53.Branched.Rescan.Period
