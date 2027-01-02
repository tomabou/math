import NR15.Track.Success
import NR15.Root.GalleryBases
import NR15.Root.DriveRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Gallery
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


abbrev Main (F : Type) := Envelope F × Haul.Ask F
abbrev Sheet (F : Type) := Main F × Edition F
abbrev Output (F : Type) := Phase.Pair F × (Cargo.Canvas F × Gate.Track.Cache F) × Tend.Pack F

def touch (x : Sheet F) : Carrier.Args F :=
  ((capacity x.1.1.1.1.1,Gate.extent x.2.2.2.1),x.2.1.1.2.2.1.2,x.2.2.1)

def relay (x : (Sheet F × Gate.Track.Request F) × Port.Factors F) : Gate.Track.Delta F :=
  let y := x.1.1
  let t := y.2.2.2
  Gate.Track.delta x.1.2 y.1.1.1.2.2 t.1 x.2 t.2.2 y.2.1.2.2.1

def shift (F : Type) [Field F] [DecidableEq F] (k : ℕ) (δ : 0 < ε) :
    Job F (Sheet F) (Gate.Track.Answer F) :=
  ((Haul.issue F).along (fun x : Sheet F => x.1.2) (by circuit)).seq <|
    ((Job.fast _ _ Carrier.quick_overlay).along (fun x => touch x.1) (by circuit)).seq <|
    (Job.step relay (by circuit)).seq (Partition.job (Gate.Track.bill_transfer k δ))

abbrev Changed (F : Type) := Sheet F × Gate.Track.Answer F
def rolled (x : Changed F) :=
  (Gate.keep x.1.2.2.2.1 x.2.1,x.1.2.2.2.2.1)
def tent (x : Changed F) := (x.1.1.1.1.1.1,x.1.2.1.1.2.2)
def canvas (x : Changed F) (d : Pile.Deck) :=
  let cp := confirmed x.1.1.1.1
  Cargo.draw (rolled x).1 (rolled x).2 x.1.2.2.1 d (Cargo.tick cp) (Cargo.cap cp)
abbrev Stock (F : Type) := ((Changed F × Pile.Deck) × Cargo.Desk F) × Display.Lamps
def stockpile (y : Stock F) : Tend.Bundle F × Cargo.Canvas F :=
  let x := y.1.1.1
  let t := x.1.2.1
  let a := x.1.1.2
  let u := a.1.1.2.2
  (((y.1.2,(u.2.2.1,y.2.1),Cargo.book a.2.1.1,t.2.2.2),t.2.1),canvas x y.1.1.2)
def outline (x : Changed F × Pile.Deck) (args : Tend.Bundle F × Cargo.Canvas F) :
    (Phase.Pair F × (Cargo.Canvas F × Gate.Track.Cache F)) × Tend.Bundle F × Cargo.Canvas F :=
  (((tent x.1).2,args.2,x.1.2.2),args)
def prepare (F : Type) [Field F] [DecidableEq F] :
    Job F (Changed F) ((Phase.Pair F × (Cargo.Canvas F × Gate.Track.Cache F)) ×
      Tend.Bundle F × Cargo.Canvas F) :=
  ((Job.fast _ _ Pile.quick_rebuild).along rolled (by circuit)).seq <|
    ((Job.fast _ _ quick_chamber).along (fun x => tent x.1) (by circuit)).seq <|
    ((Job.fast _ _ quick_lamps).along (fun x => ((tent x.1.1).1,(tent x.1.1).2.1.1))
      (by circuit)).seq <|
    Job.step (fun x : Stock F => outline x.1.1 (stockpile x)) (by circuit)
def next (δ : 0 < ε) (k : ℕ) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F (Main F) (Output F) :=
  ((job F δ).along Prod.fst (by circuit)).seq <|
    ((shift F k δ).along _root_.id (by circuit)).seq <|
    (prepare F).seq <|
      ((Tend.supply δ J).along Prod.snd (by circuit)).seq <|
      Job.step (fun x => (x.1.1.1,x.1.1.2,x.2)) (by circuit)

end NR15.Root.Board.Gallery
