import NR15.Root.BeginIssue
import NR15.Root.BeginQuick
import NR15.Root.TaxRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable {φ : ℕ → Axis I Y} {d : ℕ}
    (w : Board.Setup M W o rank γ id v)
    (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (space : Space (total v) N Q₀ R L₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (size : (complex Y).card ≤ R)
    (named : Named (slot v id) (color γ) (namesOf Y (W \ ∅)) v (2*N+1) φ)
    (sound : TF.Sound F J₁)
local notation "jKit" => Band.kit N Q₀ G H₁
local notation "act" => stars I rank o
local notation "own₀" => Begin.owner I rank o
local notation "start" => Phase.opening v

abbrev Front (F : Type) := Tax.Info F × Phase.Pair F
abbrev Raw (F : Type) := Front F × Cargo.Canvas F
abbrev Home (F : Type) := Raw F × Cache F
abbrev ListOf (F : Type) := (Home F × Cargo.Desk F) × Stack

def send (x : Raw F × Port.Factors F) :=
  Gate.Track.seed x.1.1.1.1.2 (Cargo.panel x.1.2) x.2
def launch (F : Type) [Field F] [DecidableEq F] (δ : 0 < ε) :
    Job F (Raw F) (Cache F) :=
  ((Job.fast _ _ quick_consume).along
    (fun x : Raw F => (x.1.1.1.1,x.1.2,x.2)) (by circuit)).seq <|
    (Job.step send (by circuit)).seq <|
    (Partition.job (Gate.Track.bill_init 5 δ)).seq <|
      Job.step Prod.snd (by circuit)
def render (x : Front F) : Env F :=
  (x.1.1.1,2*Gate.tall (plan x.1.1.2)+1,x.2.1.2)
def issueList (x : ListOf F) := ((x.1.2,x.2),x.1.1.1.2)
def put (x : ListOf F × Cargo.Canvas F) : Tax.Data F :=
  let h := x.1.1.1
  let i := h.1.1.1
  let a := plan i.1.2
  (i,(h.1.1.2,(h.1.2,h.2),x.2,Gate.tall a,Gate.short a),true)
def job (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Tax.Info F) (Tax.Data F) :=
  ((Phase.beginJob F).along (fun x : Tax.Info F => x.1.1) (by circuit)).seq <|
    ((Job.fast _ _ quick_draw).along render (by circuit)).seq <|
    ((launch F δ).along _root_.id (by circuit)).seq <|
    ((Job.fast _ _ quick_chamber).along
      (fun x : Home F => (x.1.1.1.1.1,x.1.1.2)) (by circuit)).seq <|
    ((Job.fast _ _ Begin.quick_list).along
      (fun x : Home F × Cargo.Desk F => x.1.1.1.1.1.1) (by circuit)).seq <|
    ((distribute δ J).along issueList (by circuit)).seq <|
      Job.step put (by circuit)

end NR15.Root.Board.Begin
