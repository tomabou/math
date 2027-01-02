import NR15.Gross.Prepare
import NR15.Gross.Response
import NR15.Gross.Dispatch
import NR15.Domino.Response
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


theorem min_bar (b : ℕ) (x : Attempt F c) :
    0 < Gross.bar b (total (Root.High.size (t₁ x))) * Aux.Epoch.radius (Root.High.size (t₁ x)) :=
  Nat.mul_pos (Gross.bar_one ..) (prof (t₁ x)).pos

include e₁ in
theorem replying (p : 0 ≤ δ) (ok : z.lawful π) (u : Aux.width π ≤ N₁ * factor b N₁)
    (v : Aux.height π ≤ R₁ * factor b N₁) :
    Contact.Limits (Bay.entry x) π S₁ G₂ ∧
    Contact.toll δ S₁ G₂ (Bay.entry x) π ≤ T₁ ∧
    Boat.Fare wn (rank₁ x) π T₁ := by
  obtain ⟨Y,g,y⟩ := ok
  have h := Root.High.sized stg
  obtain ⟨v₀,d₀⟩ := data_size (t:=stg) x.v.marked.stored
  obtain ⟨v₁,d₁⟩ := data_size (t:=stg) (saved x)
  refine ⟨z.limits g y (Gross.safe_height h d₀ v) (min_bar b x) le_rfl,?_,
    Gross.dispatch (prof stg) (factor_pos ..) v₁ d₁ u v (e₁.raw h p (prof stg) a.basic)⟩
  change Flag.Panel.fee δ S₁ G₂ ((Contact.feed (Bay.entry x)).1.1+Aux.width π) ≤ T₁
  rw [Jet.input_size]
  exact e₁.toll h p (prof stg) a.basic v₀ u


end NR15.Bay
