import NR53.WideLabLedgerDisplay
import NR53.Rebase

/-! Every restricted branch keeps its previous contact entries and the remaining coordinates of its test column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Crop
open Matrix Finset Module Skew
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {e : J ↪ I}
  {i j k : J} {a b : I} {L : Set I} {M : Set J} {r : Bool} {w d l : ℤ}
  {p s π u t q : I → ℤ} {v : I → F} {h : v (e j) = 1}
  {H A K : Form F (I → F)} {P₀ P₁ : FamilyOut F I} {Q₀ Q₁ : FamilyOut F J}
  {B B' : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {G G' : Ext F (J → F) ≃ₗ[F] Ext F (J → F)}
  {α β : Structure I} {α' β' : Structure J}
  {x y : Ext F (I → F)} {z z' : Ext F (J → F)}
  {κ : Archive F I} {φ : Archive F J} {o m : ℕ}
local notation "V" => I → F
local notation "W" => J → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)

variable {check : Check F J} {whereAt : ℕ → ℕ} {idx : ℕ}

theorem Tracks.entry (u : Tracks e B G) (i j : J) :
    Spin.physical (form G) i j = Spin.physical (form B) (e i) (e j) := by
  change vac (G (basisElt F i * basisElt F j)) / vac (G 1) =
    vac (B (basisElt F (e i) * basisElt F (e j))) / vac (B 1)
  have a (z : E) : vac (B (push (incl F e) z)) = vac (G z) := by rw [u,vac_push]
  rw [← a,← a,map_mul,into,into,map_one]

theorem Tracks.tip (u : Tracks e B G) (i j : J) :
    tipForm G j (axis F i) = tipForm B (e j) (axis F (e i)) := by
  change (vac (G 1))⁻¹ * firstVec (G (basisElt F i)) j =
    (vac (B 1))⁻¹ * firstVec (B (basisElt F (e i))) (e j)
  have a : vac (B 1) = vac (G 1) := by
    simpa only [map_one,u,vac_push] using congrArg vac (u 1)
  rw [← into e i,u,first_push,a]
  exact congrArg ((vac (G 1))⁻¹ * ·)
    (congrFun (take_incl e (firstVec (G (basisElt F i)))) j).symm

end NR53.Wedge.Spin.Crop
