import NR15.Gross.Pool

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


namespace Proof
variable (pf : Proof a key fare)
include pf

theorem draw : a.toll fare ≤ 100000*L₁*a.pool :=
  (prof stg).amount a.basic a.q.cost (pf.saved.trans a.available)

theorem upper : N₁*R₁ + N₁*h₁*m₁ + Bay.ceiling a fare ≤ Gross.budget N₁ a.pool :=
  (prof stg).shifted (wide_total stg) (high_rank stg) pf.draw a.basic (stretch_le stg)

theorem toll_cash (p : 0 ≤ δ) : (a.toll fare:ℝ) ≤ a.common :=
  (prof stg).cash_le p (Gross.enlarged (by decide) pf.draw le_rfl)

theorem last_cash (p : 0 ≤ δ) : Spur.price δ (fund x) (block x) (a.heavy key) ≤ a.common := by
  have g : h₁ ≤ threshold stg j₁ * stretch stg := by
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  have e : N₁ ≤ N₀ * (stretch stg)^2 := le_rfl
  have z : a.heavy key * (2*N₀*threshold stg j₁) ≤ 100000*L₁*a.pool := pf.count.trans pf.draw
  have d := (prof stg).covered a.basic (stretch_le stg) e g (small_block (x:=x)) z
  have b := small₁ (x:=x)
  exact (prof stg).prod_cash p ((Nat.mul_le_mul b b).trans (prof stg).small) d

theorem cascade_cash (p : 0 ≤ δ) (g : h ≤ 384*h₁) :
    Cascade.Charges δ (fund x) h (rate₁ x) (a.toll fare) a.common :=
  ⟨(prof stg).panels p a.basic g (Run.mean (x:=x)).le,pf.toll_cash p⟩
end Proof


end NR15.Bay
