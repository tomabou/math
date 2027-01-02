import NR15.Route.State

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w

/-- All fields of a dormant row are ordinary scalars or empty
tables.  No data from a completed search are required to fill it. -/
class Fill (F X : Type) [Field F] [DecidableEq F] where
  val : X
  make : ∀ {α : Type}, Fixed F (fun _ : α => val)

namespace Fill
variable {Xα Yα : Type}
instance : Fill F ℕ := ⟨0,Fixed.num 0⟩
instance : Fill F ℤ := ⟨0,Fixed.int 0⟩
instance : Fill F Bool := ⟨false,Fixed.bit false⟩
instance : Fill F F := ⟨0,Fixed.lit 0⟩
instance [x : Fill F Xα] [y : Fill F Yα] : Fill F (Xα × Yα) :=
  ⟨(x.val,y.val),x.make.pair y.make⟩
instance [x : Fill F Xα] : Fill F (ℕ → Xα) := ⟨fun _ => x.val,x.make.empty⟩
end Fill

set_option synthInstance.maxSize 4096 in
def blank (F : Type) [Field F] [DecidableEq F] : Code F := Fill.val (F:=F) (X:=Code F)

set_option synthInstance.maxSize 4096 in
theorem fixed_blank {α : Type} : Fixed F (fun _ : α => blank F) :=
  Fill.make (F:=F) (X:=Code F)


end NR15.Route
