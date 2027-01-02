import NR15.Gross.Pool
import NR15.Bluff.Build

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


theorem far_delay : logFactor (fund x) ≤ 10*L₁ :=
  (prof stg).log_fund.trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ (10:ℕ)))

theorem query_delay : q.group.delay ≤ 10*L₁ := by
  change logFactor (20*(wn+1)) ≤ _
  apply Gross.log_small
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (data_size (t:=stg) (saved x)).1 1)).trans
    (Nat.le_add_right ..)

namespace Return
variable (a : Return δ k x)

theorem census_cash (p : 0 ≤ δ) : Bay.charge x ≤ a.common := by
  obtain ⟨v,d⟩ := data_size (t:=stg) x.v.marked.stored
  have r := (prof stg).light v d (census_count x) (Root.High.narrow (t:=stg) x.valid.fresh) a.basic
  apply le_trans _ ((prof stg).cash_le p r)
  unfold Bay.charge
  push_cast;exact le_rfl

theorem marking (p : 0 ≤ δ) : a.q.group.measure ≤ 2*a.common := by
  obtain ⟨v,d⟩ := data_size (t:=stg) (saved x)
  exact a.q.measure.trans
    ((prof stg).payoff p a.basic v d (pairs_N stg) small_block (reach_high x))

theorem overall (p : 0 ≤ δ) : Jet.fare δ a.q ≤ 6*a.common := by
  obtain ⟨v,d⟩ := data_size (t:=stg) (saved x)
  have u := (prof stg).moves p a.basic v d small_block (reach_high x)
  have r := (prof stg).paths p a.basic v walked small_block
  have h := (prof stg).panels p a.basic (panel_small (x:=x)) (w:=56*m₁+8) le_rfl
  exact (add_le_add (add_le_add (add_le_add (add_le_add (a.marking p) (a.read_cash p))
    u) r) h).trans (show 2*a.common+a.common+a.common+a.common+a.common ≤ 6*a.common by
      exact le_of_eq (by ring))
end Return


end NR15.Bay
