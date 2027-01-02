import NR15.Root.TaxPending

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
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

abbrev Info (F : Type) := (Port.View F × Kit) × ℕ × ℕ
abbrev Data (F : Type) := Info F × Gallery.Output F × Bool
abbrev Wave (F : Type) := Data F × Drive.Metered F

def live (x : Data F) : Bool := x.2.2 && decide (x.2.1.1.1.1.1 < x.1.2.2)
def pack (v : View F) (kit : Kit) (R g : ℕ) : Info F := ((v,kit),R,g)
def run (v : View F) (kit : Kit) (R g : ℕ) (s : Phase.Pair F)
    (z u : Place (Axis I Y) F) (ca : Cache F) (p q : ℕ) (b : Bool) : Data F :=
  (pack v kit R g,Tax.value s z u ca p q,b)

def prepare (x : Data F × Cargo.Desk F) : Drive.Seed F :=
  let info := x.1.1
  let y := x.1.2.1.2
  (((Haul.bundle info.1.2 (Cargo.panel y.1.1) x.2,y.1.2),y.2.1),y.2.2)
def warm (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Data F) (Drive.Metered F) :=
  ((Job.fast _ _ quick_chamber).along (fun x : Data F => (x.1.1.1,x.2.1.1)) (by circuit)).seq <|
    (Job.step prepare (by circuit)).seq (Drive.scan δ J 5)
def won (x : Wave F) : Bool := decide (0 < Haul.decision x.2.1.2.2.2)
def news (x : Wave F) : Gallery.Main F :=
  let f := x.1.1
  let y := x.2.1
  let v := y.1.2.1
  ((((f.1.1,v.1),v.2,y.2.2.2),x.1.2.1.1,f.2),Drive.offset ((y.1,y.2.1),x.2.2))

def advance (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Data F) (Data F) :=
  ((warm δ J).along _root_.id (by circuit)).seq <|
    Job.toggle won (by circuit)
      (((Gallery.next δ 5 J).along news (by circuit)).seq <|
        Job.step (fun x => (x.1.1.1,x.2,true)) (by circuit))
      (Job.step (fun x => (x.1.1,x.1.2.1,false)) (by circuit))
def cycle (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Data F × ℕ) (Data F) :=
  (advance δ J).loop live (by circuit)

end NR15.Root.Board.Tax
