import NR15.Bluff.Order

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 270000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill

open NR15.Bluff NR15.Jet
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
variable {i j : Fin (wide₁ x)} {l : ℕ}


namespace OriginMap
variable (z : OriginMap a.q)
include z

theorem named (key : Mem ℕ) : ∀ i, (a.log key).1 (z.e i).val = i.val :=
  z.map.back

theorem back : ∀ i, a.back (z.e i) = i := by
  intro i
  ext
  change (if Jet.index x (z.e i).val < wn then Jet.index x (z.e i).val else 0) = i.val
  rw [show Jet.index x (z.e i).val = i.val from z.map.back i,ite_eq_left i.isLt]

omit z in
theorem price (key : Mem ℕ) :
    (fun j : Fin wo => Bluff.left (a.lineIn key) j.val) = (pay₀ ∘ a.back) := by
  funext j
  exact a.money_ok (a.back j)

theorem exact_log (key : Mem ℕ) :
    Ledge.Exact arr (rank₀ x) z.hit (pay₀ ∘ a.back)
      ((fun r : Fin wn => key r.val) ∘ a.back) (a.log key) := by
  have p := sound₀ x
  rw [←price key]
  apply Ledge.exact_of z.record.1 p
  intro i
  exact table_eq p (census_ok x) z.recorded (a.lineIn key)

theorem preserved (pf : Proof a key fare) :
    Aux.Retained where₀ a.tree (a.log key) a.back z.hit :=
  z.corrected pf z.back (z.exact_log key) (z.named key)

theorem identity (pf : Proof a key fare) (o : Fin wo) (s : Aux.survives where₀ (a.log key) o) :
    z.transfer (Skew.axis F o) = Skew.axis F (a.back o) :=
  z.axes pf z.back (z.exact_log key) (z.named key) o s

end OriginMap


end NR15.Bay
