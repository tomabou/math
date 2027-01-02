import NR15.Flag.SailCash
import NR15.Flag.SailReady
import NR15.Flag.CassetteIssue
import NR15.Flag.HearthCard
import NR15.Flag.TorchCert
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

/-- Input data fixed throughout the execution of a chain. -/
abbrev Lists (F : Type) := Torch.Plan F × Mem (Ids × Ids)
abbrev Header (F : Type) := (Sail.Survey F × Lists F) × Ramp.Bridge.Index
/-- Changing numerical data. -/
abbrev Status (F : Type) :=
  Mem Card × TagTree.Array × Grid F × ℤ × ℕ × Bundle.Packet
abbrev State (F : Type) := Header F × Status F × Cassette.Record F
abbrev Task (F : Type) := Cascade.Call F × State F
abbrev Gift (F : Type) := Hearth.Seal F × Cassette.History F

def view (v : State F) : Ramp.Bridge.Index × Ramp.Bridge.Book F :=
  (v.1.2,v.2.2.1)

def agenda (v : Task F) := v.2.1.1.1.1
def mark (v : Task F) := v.2.1.1.1.2.2.2 v.1.1
def name (v : Task F) := (mark v).1
def pale (v : Task F) := (mark v).2
def place (v : Task F) := ((agenda v).2.1,name v)
def memory (v : Task F) := v.2.2.1
def book (v : Task F) := v.2.2.2
def shape (v : Task F) := (agenda v).2.2.2
def keys (v : Task F) := (shape v).1
def postIds (v : Task F) :=
  if pale v then Fold.body (Bottom.lists (place v))
  else Fold.core (Bottom.lists (place v))
def sectionAt (v : Task F) := v.2.1.1.2.1.2.2 (name v)
def audience (v : Task F) := v.2.1.1.2.2 (name v)
def bound (v : Task F) := v.2.1.2.2.1
def levels (v : Task F) := v.2.1.2.2.2
def trials (v : Task F) := (memory v).2.2.1
def row (v : Task F) (d : Bool) := trials v (Torch.code (name v) d)
def tags (v : Task F) := (memory v).2.1
def shift (v : Task F) := (memory v).2.2.2.1
def base (v : Task F) := (memory v).2.2.2.2.1
def packet (v : Task F) := (memory v).2.2.2.2.2
def boat (v : Task F) := Sail.ship (place v).1 (agenda v).1 (memory v).1 (name v)
def demand (v : Task F) : Hearth.Demand F :=
  let work : Hearth.Job F :=
    ((boat v,(sectionAt v).1,v.1.2.2,row v false,tags v),keys v,shift v)
  ((work,(audience v).1,bound v,levels v),trials v)
def bid (v : Task F) : Hearth.Bid F :=
  let page := (sectionAt v).2
  let pin := Wharf.pin (boat v).2 + 1
  let prompt : Brine.Request F :=
    ((page.1.1,(packet v,pin),(fun _ _ => 0),base v,tags v),keys v,v.1.2.2,row v true)
  (((prompt,page,shift v),(audience v).2,bound v,levels v),trials v)

def black (v : Task F) (g : Hearth.Seal F × Copper.Reply F) : Gift F :=
  (g.1,store (book v).2.1 v.1.1 (demand v,g.2),(book v).2.2)
def white (v : Task F) (g : Hearth.Seal F) : Gift F :=
  (g,(book v).2.1,store (book v).2.2 v.1.1 (bid v))

abbrev Parcel (F : Type) := Task F × Gift F
def ticket (v : Parcel F) : Cassette.Request F :=
  (((v.1.1.1,(shape v.1).2,keys v.1,postIds v.1),book v.1),v.2)
def card (v : Parcel F) : Chamber.Entry F :=
  (place v.1,v.2.1.1.1.2.2)
def amend (v : Parcel F) (u : Card) : Status F :=
  let a := v.2.1
  (store (memory v.1).1 (name v.1) u,a.1.2.1,a.2,a.1.2.2.1,a.1.2.2.2,a.1.1.2.2)
def save (v : Parcel F) : State F :=
  (v.1.2.1,amend v (Chamber.card (card v)),Cassette.add (ticket v))

end NR15.Flag.Aux.Vessel
