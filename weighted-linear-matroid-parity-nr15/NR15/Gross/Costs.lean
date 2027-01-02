import NR15.Gross.Stage
import NR15.Gross.Loads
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
set_option maxHeartbeats 480000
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

local notation "N₀" => Root.High.wide (t₁ x)
local notation "R₀" => Root.High.high (t₁ x)
local notation "h₁" => NR15.Flag.Aux.Epoch.radius (Root.High.size (t₁ x))
local notation "P₁" => scale₁ x
local notation "cap₁" => (fun i : Fin wn => key i.val)
local notation "g₁" => Prod.fst (Prod.snd (Run.out (Return.q a)))
local notation "h₂" => Prod.fst (Prod.snd (Return.board a))

open NR15.Break
variable {K : Grid F}

local notation "stg" => t₁ x
local notation "dims" => Root.High.size (t₁ x)
local notation "N₁" => total (Root.High.size (t₁ x))
local notation "R₁" => NR15.Flag.Aux.Epoch.rank (Root.High.size (t₁ x))
local notation "L₁" => logFactor (total (Root.High.size (t₁ x)))
local notation "j₁" => turn₁ x
local notation "m₁" => Attempt.count x
local notation "term₀" => NR15.Flag.Aux.Epoch.unit δ k (Root.High.size (t₁ x))
local notation "load₀" => Root.High.Body.load (Attempt.v x)
variable {l : ℕ}
local notation "bas" => Gross.area N₁ R₁ h₁ m₁
local notation "N'" => total (Root.High.size t)
local notation "R'" => NR15.Flag.Aux.Epoch.rank (Root.High.size t)
local notation "H'" => NR15.Flag.Aux.Epoch.radius (Root.High.size t)


theorem walked : limit x ≤ 16*h₁ :=
  (min_le_left ..).trans (Nat.mul_le_mul_left _ (Root.High.radius_le stg x.room))

theorem charge_walk : surcharge x ≤ 20000*L₁*bas := by
  have r : Current.all x.v.scale wo ≤ 3*N₁*R₁ :=
    weight_max (t:=stg) x.v.marked.stored x.v.j
  have v := Descent.dyadic_le (Current.all x.v.scale wo)
  have w := (prof stg).log_mass r
  have u : Current.rate x.v.scale wo ≤ 67*L₁ := by
    have := logFactor_pos N₁
    unfold Current.rate;omega
  exact (prof stg).charge (wide_total stg) u (Nat.mul_le_mul_left _
    (Root.High.radius_le stg x.room.le))

namespace Run
variable (q : Run x)

theorem count_hit : #q.z.source.hit.toFinset = 2*m₁ := by
  change #(Shoal.hits (layout q.z.τ) (axis x) (alloc x)).toFinset = _
  rw [Regrade.count,Run.switches]
  rfl

theorem mean : rate₁ x = 56 * m₁ + 8 := by
  unfold rate₁ Shoal.extra
  rw [Run.switches]
  rfl

theorem normal : Deposit.weight q.z.source ≤ 3*N₁*R₁ :=
  weight_max (t:=stg) (saved x) j₁

theorem cost : q.fee ≤ 5000*L₁*bas :=
  (prof stg).deposit (data_size (t:=stg) (saved x)).1 q.normal walked
    (wide_total stg) q.count_hit.le
    (Nat.mul_le_mul (wide_total stg) (Root.High.radius_le stg x.room))
    (mean (x:=x)).le ((prof stg).short q.normal)

theorem time : Descent.expense q.z.source ≤ 2000*bas :=
  (prof stg).visit (data_size (t:=stg) (saved x)).1 walked q.count_hit.le

theorem logbook : q.k * wn ≤ 32*bas :=
  (prof stg).expand (data_size (t:=stg) (saved x)).1 walked (q.trip.map.spent.1.trans q.whole_length)
end Run


end NR15.Bay
