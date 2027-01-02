import NR15.Root.HaulEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Haul
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Stroll.Place I F}

open Stroll WP.Wire
variable {kit : Gate.Track.Kit} {level : Gate.Track.Level} {u₀ : Gate.Spec}
    {cache cache' : Gate.Track.Cache F} {rep : Gate.Horizon.Report F}
    {D' : Port.Factors F} {β : Bool}

open Gate.Track
variable {k₁ : ℕ} {ω₁ : ℝ} {x₁ : Stroll.Place I F}

variable {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

abbrev Pulse (F : Type) := Ask F × ℕ × Bool × Gate.Horizon.Report F
def pulse (x : Ask F) (t : ℕ) (go : Bool) (rep : Gate.Horizon.Report F) : Pulse F :=
  (x,t,go,rep)
def active (u : Pulse F) := u.2.2.1
def waiting (x : Pulse F) : Stroll.Plan F × Stroll.Span F :=
  ((x.1.1.1.2.2,rate (plan x.1.1.1.1),x.2.1),x.1.2)
def send (x : Pulse F) (y : Stroll.Span F) : Ask F := (x.1.1,y)
def again (x : Ask F) (q : Gate.Horizon.Report F) :=
  decide (decision q = 0) && decide (0 < (deck x.2.1.1).1.1)
def respond (x : Ask F) (lim : ℕ) (out : Output F) : Pulse F :=
  let go := again x out.1
  let y := if go then ((x.1.1,out.2),x.2) else x
  pulse y (2*lim) go out.1

def beat (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) (k : ℕ) :
    Job F (Pulse F) (Pulse F) :=
  ((stint δ J).along waiting (by circuit)).seq <|
    (Job.step (fun x : Pulse F × Stroll.Span F => (send x.1 x.2,x.1.2.1)) (by circuit)).seq <|
      ((question F k δ).along Prod.fst (by circuit)).seq <|
        Job.step (fun x => respond x.1.1 x.1.2 x.2) (by circuit)

def empty (F : Type) [Field F] : Gate.Horizon.Report F :=
  ((((0,0),(0,fun _ => 0),fun _ => false),fun _ => 0),(0,fun _ => false),
    fun _ => 0,fun _ => ((0,0),fun _ => 0))

abbrev Start (F : Type) := (Root F × Cache F) × Canvas F
def make (x : Start F) :=
  pulse (x.1,Stroll.span x.2 (Marks.blank x.2) 0 0) 1 true (empty F)

def run (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) (k : ℕ) :
    Job F (Start F × ℕ) (Pulse F) :=
  (Job.step (fun x : Start F × ℕ => (make x.1,x.2)) (by circuit)).seq
    ((beat δ J k).loop active (by circuit))

end NR15.Root.Haul
