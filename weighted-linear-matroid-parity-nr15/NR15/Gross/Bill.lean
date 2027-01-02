import NR15.Gross.Deal
import NR15.Gross.Ledger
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
variable (d : Deal δ k x)
include e₁

theorem paid_change :
    Aux.Epoch.charge δ b dims d.w ≤ d.cost J := by
  apply e₁.charge (Root.High.sized stg)
  rw [d.info.bill]
  exact (Nat.add_le_add_left d.info.loss _).trans d.run.pay.upper

theorem bill (p : 0 ≤ δ) : (d.move J).Bill δ (3*J+2) l b m₁ := by
  have w := (d.run.pay.ready e₁ p).2.2
  refine ⟨w,fun Z π h => ⟨(d.info.send b Z π h).1,w,?_⟩⟩
  exact e₁.bill (Root.High.sized stg) d.run.a.bulk d.run.pay.balance (d.paid_change e₁)

theorem paid_input (D : ∀ x : Attempt F c, Deal δ k x) (p : 0 < δ) :
    Paced F Attempt.input (fun x => ((D x).move J).sent) (fun x => ((D x).move J).before)
      (fun x => factor l (total (Root.High.size x.v.t))) := by
  have f := fun x => (D x).run.pay.ready e₁ p.le
  have a₀ := Jet.pay_result (X:=id) (A:=fun x => (D x).run.a)
    (T:=fun x => (D x).cost J) (E:=fun x => factor l (total (Root.High.size x.v.t)))
    p (fun x => (D x).run.pay) (fun x => (f x).1) (fun x => (f x).2.1)
  exact a₀.congr (fun x => ((D x).sent J).symm)

end Deal

end NR15.Bay
