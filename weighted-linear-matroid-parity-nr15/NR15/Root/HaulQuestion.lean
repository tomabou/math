import NR15.Root.HaulFrame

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
abbrev Root (F : Type) := Kit × Gate.Board × Desk F
abbrev Ask (F : Type) := (Root F × Cache F) × Stroll.Span F
def bundle (kit : Kit) (B : Gate.Board) (v : Desk F) : Root F := (kit,B,v)
def query (r : Root F) (cache : Cache F) (c : Canvas F) (d : Diary F)
    (p q : ℕ) : Ask F := ((r,cache),Stroll.span c d p q)

def command (kit : Kit) (B : Gate.Board) (v : Desk F) (cache : Cache F)
    (c : Canvas F) (d : Diary F) (p q : ℕ) :=
  request kit B cache (panel c) (ink v c) d.1 (meter c d p q)

def material (x : Ask F) : Carrier.Args F :=
  let v := x.1.1.2.2
  let c := x.2.1.1
  ((v.1.2,mass c),v.1.1.1,notes c)

def bind (x : Ask F × Port.Factors F) :=
  let y := x.1
  let t := y.2
  request y.1.1.1 y.1.1.2.1 y.1.2 (panel t.1.1) x.2 t.1.2.1
    (meter t.1.1 t.1.2 t.2.1 t.2.2)

def issue (F : Type) [Field F] [DecidableEq F] : Job F (Ask F) (Request F) :=
  ((Job.fast _ _ Carrier.quick_overlay).along material (by circuit)).seq
    (Job.step bind (by circuit))

abbrev Output (F : Type) := Gate.Horizon.Report F × Cache F

def question (F : Type) [Field F] [DecidableEq F] (k : ℕ) (δ : 0 < ε) :
    Job F (Ask F) (Output F) :=
  ((issue F).seq (Partition.job (bill_ask k δ))).along _root_.id (by circuit) |>.seq <|
    ((Job.fast _ _ quick_recover).along
      (fun x => ((x.1.1.1.1,x.1.1.1.2.1),x.1.1.2,x.2)) (by circuit)).seq <|
    Job.step (fun x => (x.1.2,x.2)) (by circuit)

theorem run_issue (h : v.1.2 + mass c + 1 ≤ n) :
    (issue F).Runs (query (bundle kit B v) cache c d₀ p₀ q₀)
      (command kit B v cache c d₀ p₀ q₀) n :=
  ⟨(query (bundle kit B v) cache c d₀ p₀ q₀,ink v c),⟨rfl,rfl,h⟩,rfl,
    (Nat.succ_pos _).trans_le h⟩

end NR15.Root.Haul
