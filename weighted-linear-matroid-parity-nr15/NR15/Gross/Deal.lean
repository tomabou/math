import NR15.Gross.Prepare
import NR15.Break.Cargo
import NR15.Cascade.Passage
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


def Deal (δ : ℝ) (k : ℕ) (x : Attempt F c) := Continuation δ k x

theorem enter (x : Attempt F c) (p : 0 ≤ δ) (h : 4352 ≤ k) : Nonempty (Deal δ k x) :=
  continue_at x p h

namespace Deal
variable (d : Deal δ k x)

abbrev run : Continuation δ k x := d
def src : OriginMap d.run.a.q := Classical.choice d.run.a.q.source
def w : Change x.v.d (d.run.a.output (d.run.a.returnGrid d.run.key)).d :=
  Classical.choose (d.src.certificate (d.run.a.returnGrid d.run.key) d.run.pay)
theorem info : Break.Certificate d.w (d.run.a.log d.run.key) (send x d.run.a.cargo) d.src.lawful x.count
    dims (Bay.ceiling d.run.a d.run.fare) :=
  Classical.choose_spec (d.src.certificate (d.run.a.returnGrid d.run.key) d.run.pay)

def cost (J : ℕ) := Gross.payroll δ J dims d.run.a.pool

def move (J : ℕ) : Move x.v (Jet.Cache F) :=
  ⟨d.run.a.output (d.run.a.returnGrid d.run.key),d.w,Jet.cache d.run.a,d.cost J,
    send x d.run.a.cargo,fun _ => d.cost J⟩

theorem sent (J : ℕ) : (d.move J).sent = Jet.output d.run.a d.run.key := by
  unfold Move.sent move Jet.output
  simp only [d.info.log]

theorem success (J : ℕ) (g : 4194304 ≤ c) : x.Success (d.move J) := by
  refine ⟨⟨rfl,rfl,d.run.a.valid d.run.pay.display g,d.info.valid⟩,?_,?_,?_⟩
  · rfl
  · rfl
  · rfl
end Deal


end NR15.Bay
