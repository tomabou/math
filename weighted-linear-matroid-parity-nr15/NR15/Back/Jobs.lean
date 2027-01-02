import NR15.Back.Fork

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}
variable {cfg₀ : Settings F X} {idx idx₁ idx₂ : Index F} {pin : Union.Pin} {ac : Request F} {sc : Scan F X}

/-- A suspended binary split needs only the borrowed active value and
the journal entry to install when the second child begins. -/
abbrev Frame (F : Type) := Film F × Action F
abbrev Context (F : Type) := Stack (Frame F)
abbrev State (F X : Type) := Settings F X × Index F × Context F × ℕ
abbrev Job (F : Type) := (ℕ × ℕ) × Request F × Msg F
abbrev Queue (F : Type) := Stack (Job F)
abbrev Out (F X : Type) := Flow.Out (State F X) (Msg F) (Job F)
abbrev Word (F X : Type) := Inside (State F X) (Job F)
abbrev Entry (F X : Type) := State F X × Msg F
abbrev Shape (F : Type) := Mem (Vector F)

def blankPin : Union.Pin := Union.start fun _ => 0
def nilR (F : Type) [Field F] : Request F := ((blankPin,0),shell F,shell F)
def nullFrame (F : Type) [Field F] : Frame F := (shell F,Atlas.take F 0)

def post (m : Msg F) : Job F := ((0,0),nilR F,m)
def walk (a : Request F) : Job F := ((1,0),a,blank F)
def testPair (x d : Film F) : Job F := ((2,0),((blankPin,0),x,d),blank F)
def bindAt (x d : Film F) : Job F := ((3,idOf x),((blankPin,0),x,d),blank F)
def order (m : Msg F) : Job F := ((4,0),nilR F,m)
def endJob (F : Type) [Field F] := post (blank F)
def back (F : Type) [Field F] := post (WP.pop F)
def rest (z : Word F X) := z.1.2
def st (z : Word F X) := z.1.1
def req (z : Word F X) := z.2.2.1
def item (z : Word F X) := z.2.2.2
def tag (z : Word F X) := z.2.1.1
def group (z : Word F X) := z.2.1.2

def index (s : State F X) := s.2.1
def frame (s : State F X) := s.2.2.1
def depth (s : State F X) := s.2.2.2
def update (s : State F X) (v : Index F) : State F X := (s.1,v,s.2.2)
def pause (s : State F X) (d : ℕ) : State F X := (s.1,index s,frame s,d)
def suspend (s : State F X) (a : Frame F) : State F X :=
  (s.1,index s,Stack.put a (frame s),0)
def resume (s : State F X) : State F X :=
  (s.1,index s,Stack.pop (nullFrame F) (frame s),0)
def output (s : State F X) (l : Queue F) (d : ℕ) (m : Msg F) : Out F X :=
  (((s,l),d),m)
def waiting (s : State F X) (l : Queue F) (d : ℕ) := output (pause s 1) l d (blank F)
def query (x y : Film F) : Msg F :=
  (((12,0,0),(lazy x,0,((lazy y,0),0,fun _ => 0))), (x.1,y.1),(blank F).2.2)

def send (s : State F X) (x d : Film F) (l : Queue F) : Out F X :=
  if Heap.label s.1.tall (index s).1 (idOf x) = Heap.label s.1.tall (index s).1 (idOf d) then
    output s l 0 (blank F)
  else output (update s (publish s.1.tall (index s) x d)) l 0 (query x d)

def ship (z : Word F X) := send (st z) (req z).2.1 (req z).2.2 (rest z)
def postIt (z : Word F X) := output (st z) (rest z) 0 (item z)

def bindAs (s : State F X) (x d : Film F) (l : Queue F) : Out F X :=
  output (update s (record (index s) (idOf x) d)) l 0 (WP.weld F (key x) (key d))

def assign (z : Word F X) := bindAs (st z) (req z).2.1 (req z).2.2 (rest z)

end Back
end NR15.WP
