import NR15.Gross.Costs
import NR15.Gross.Paid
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


variable (t)
theorem pairs_N : t.pairs ≤ N' :=
  le_trans (b:=Root.High.wide t) (by unfold Root.High.wide;omega) (wide_total t)

theorem stretch_le : stretch t ≤ 2097152*logFactor N' :=
  Nat.mul_le_mul_left _ (logFactor_mono (le_trans (b:=Root.High.wide t) (by unfold Root.High.wide;omega) (wide_total t)))
variable {t}

theorem small_block : block x ≤ 64*h₁ := le_rfl

theorem panel_small : Run.panel x ≤ 384*h₁ := by
  change 6*(64*h₁) ≤ _
  omega

theorem small₁ : block x ≤ 384*h₁ := by
  have := small_block (x:=x);omega

theorem settle_size : 2*q.len ≤ 64*m₁*h₁ := by
  have u := q.whole_length.trans (Nat.mul_le_mul_left _ walked)
  exact (Nat.mul_le_mul_left 2 u).trans (le_of_eq (by ring))

namespace Return
variable (a : Return δ k x)
def pool := bas + a.saved_cost
def common := Gross.cash δ N₁ R₁ a.pool

theorem basic : bas ≤ a.pool := Nat.le_add_right ..
theorem available : a.saved_cost ≤ a.pool := Nat.le_add_left ..
theorem bulk : a.increment ≤ 25000*L₁*bas := by
  unfold increment
  linarith only [charge_walk (x:=x),a.q.cost]
theorem space (p : 0 ≤ δ) : (fund x:ℝ) ≤ a.common := by
  change ((N₁*L₁:ℕ):ℝ) ≤ a.common
  rw [Nat.cast_mul];exact (prof stg).fund p a.basic
theorem first_cash (p : 0 ≤ δ) : Jet.ticket δ x ≤ a.common :=
  (prof stg).entry p a.basic small_block (by exact le_rfl)
theorem read_cash (p : 0 ≤ δ) : Jet.readPrice x ≤ a.common :=
  (prof stg).reads p a.basic small₁ (Nat.zero_le _)
theorem start (p : 0 ≤ δ) : Jet.fee δ x ≤ a.common :=
  max_le (a.first_cash p) (max_le (a.read_cash p)
    ((prof stg).panels p a.basic small₁ (w:=Firth.amount stg x.o)
       (show 16*m₁+8 ≤ 56*m₁+8 by omega)))
theorem settled (p : 0 ≤ δ) : Jet.settling a ≤ a.common :=
  (prof stg).reads p a.basic small₁ settle_size
theorem descent (p : 0 ≤ δ) : Jet.bill a.q ≤ a.common :=
  (prof stg).cash_le p (Gross.pay (by decide) a.q.time a.basic)
theorem length (p : 0 ≤ δ) : (a.q.k:ℝ)*wn ≤ a.common := by
  rw [← Nat.cast_mul]
  exact (prof stg).cash_le p (Gross.pay (by decide) a.q.logbook a.basic)
theorem positive (p : 0 ≤ δ) : 1 ≤ a.common :=
  (prof stg).one_cash p a.basic
end Return


end NR15.Bay
