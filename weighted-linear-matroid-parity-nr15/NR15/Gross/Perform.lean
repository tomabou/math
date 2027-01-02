import NR15.Gross.Bill
import NR15.Gross.Reply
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


namespace Deal
include e₁

theorem performs (D : ∀ x : Attempt F c, Deal δ k x) (p : 0 < δ) :
    Performs Attempt.v Attempt.input (fun x => (D x).move J) δ (3*J+2) l b Attempt.count := by
  refine ⟨fun x => (D x).bill e₁ p.le,paid_input e₁ D p,?_⟩
  intro I X Z π r
  have y := fun i => (D (X i)).info.send _ (Z i) (π i) (r i)
  have f := fun i => replying (z:=(D (X i)).src) e₁ p.le (y i).2 (r i).width (r i).height
  have u := Paid.input (F:=F) (T:=fun i => (D (X i)).cost J)
    (a:=fun i => ((X i).input,((D (X i)).move J).sent,π i))
  have h := u.snd.fst.snd.snd
  exact Jet.respond (s:=fun i => (D (X i)).run.a.cargo) (y:=X)
    (H:=fun i => Gross.bar b (total (Root.High.size (X i).v.t)) *
      Aux.Epoch.radius (Root.High.size (X i).v.t))
    (G:=fun i => Gross.bar b (total (Root.High.size (X i).v.t)) *
      Aux.Epoch.radius (Root.High.size (X i).v.t) + 4*(X i).count)
    p h.fst h.snd u.snd.snd (fun i => (f i).1) (fun i => (f i).2.1) (fun i => (f i).2.2)

end Deal

theorem canPivot (F : Type) [Field F] [DecidableEq F] (p : 0 < δ) (g : 4194304 ≤ c)
    (b : ℕ) : CanPivot F δ c b := by
  obtain ⟨J,l,e⟩ := Gross.ladder δ 4352 b
  let D : ∀ x : Attempt F c, Deal δ 4352 x := fun x => Classical.choice (enter x p.le le_rfl)
  exact ⟨3*J+2,l,Jet.Cache F,fun x => (D x).move J,fun x => (D x).success J g,Deal.performs e D p⟩


end NR15.Bay
