import NR15.Gross.Network
import NR15.Gross.Leftover
import NR15.Gross.CashOut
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

variable {J : ℕ} (e₁ : Gross.Ladder δ k b J l)
local notation "T₁" => Gross.payroll δ J dims (Return.pool a)
local notation "E₁" => factor l N₁
local notation "B₁" => Gross.bar b N₁
local notation "S₁" => B₁*h₁
local notation "G₂" => S₁ + 4*m₁
variable {π : Aux.Table F} {z : OriginMap a.q} (pf : Proof a key fare)


namespace Proof
include e₁ pf

theorem required (p : 0 ≤ δ) :
    6*a.common ≤ T₁ ∧ a.T + a.q.k*(wn:ℝ) ≤ T₁ ∧ a.T ≤ T₁ := by
  have q : 10 * a.common + term₀ * a.pool ≤ T₁ :=
    e₁.pre (Root.High.sized stg) a.pool
  have z : 0 ≤ term₀ := zero_le_one.trans ((Root.High.sized stg).cost p k)
  have w := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr a.available) z
  have y := a.positive p
  have d : 0 ≤ term₀ * a.saved_cost := mul_nonneg z (Nat.cast_nonneg _)
  have u := a.length p
  have v := pf.time p
  constructor
  · linarith only [q,w,y,d]
  constructor <;> linarith only [q,w,y,u,v]

theorem ready (p : 0 ≤ δ) :
    Jet.Full a key fare T₁ E₁ ∧ Bay.charge x ≤ T₁ ∧ 1 ≤ T₁ := by
  obtain ⟨h,y,w⟩ := pf.required e₁ p
  have r := a.positive p
  have v : a.common ≤ T₁ := by linarith only [h,r]
  have z : 2*a.common ≤ T₁ := by linarith only [h,r]
  have u := e₁.query _ (Root.High.sized stg)
  have g : Jet.Fits a T₁ E₁ :=
    ⟨(a.space p).trans v,(a.first_cash p).trans v,(a.start p).trans v,
      (a.descent p).trans v,(a.read_cash p).trans v,(a.overall p).trans h,
      (a.marking p).trans z,w,(a.settled p).trans v,far_delay.trans u,query_delay.trans u⟩
  have l₀ (d : ℕ) (f : d ≤ 384*h₁) :
      Cascade.Charges δ (fund x) d (rate₁ x) (a.toll fare) T₁ :=
    ⟨(pf.cascade_cash p f).bill.trans v,(pf.toll_cash p).trans v⟩
  exact ⟨⟨g,y,l₀ _ panel_small,l₀ _ small₁,(pf.last_cash p).trans v⟩,
    (a.census_cash p).trans v,r.trans v⟩
end Proof

end NR15.Bay
