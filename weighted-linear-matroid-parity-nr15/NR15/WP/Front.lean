import NR15.WP.Program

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

namespace Front
open WP.Union

abbrev Mode (X : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Rows × X
abbrev Slot (F : Type) := Head F × ℕ
abbrev State (F X : Type) := Mode X × Pin × Mem (Slot F)
abbrev Job (F : Type) := (ℕ × ℕ × ℕ) × (Ref F × ℕ) × Msg F
abbrev Word (F X : Type) := Inside (State F X) (Job F)
abbrev Out (F X : Type) := Flow.Out (State F X) (Msg F) (Job F)
abbrev Queue (F : Type) := Stack (Job F)

def depth (s : State F X) := s.1.1.1.1
def rate (s : State F X) := s.1.1.1.2
def first (s : State F X) := s.1.1.2.1
def limit (s : State F X) := s.1.1.2.2
def slab (s : State F X) := s.1.2.1
def panel (s : State F X) (β : Bool) := side (slab s) β
def board (s : State F X) := s.1.2.2
def dsu (s : State F X) := s.2.1
def label (s : State F X) := key (depth s) (dsu s)
def minId (s : State F X) := lead (depth s) (dsu s)
def cell (s : State F X) := s.2.2
def atId (s : State F X) (i : ℕ) := (cell s i).1
def tip (s : State F X) (i : ℕ) := (cell s i).2
def tone (s : State F X) (i : ℕ) := kind (atId s i)
def keyAt (s : State F X) (i : ℕ) := name (atId s i)
def target (s : State F X) (i : ℕ) : Ref F :=
  if i < limit s then direct F i else raw (vec (col (atId s i))) (limit s)
def remember (s : State F X) (i : ℕ) := hold (keyAt s i) (target s i)
def weight (s : State F X) (i : ℕ) := (panel s (tone s i)).1
def merge (s : State F X) (i j : ℕ) : State F X :=
  (s.1,link (depth s) (dsu s) i j,cell s)

def code (w : Job F) := w.1.1
def larger (w : Job F) := w.1.2.1
def earlier (w : Job F) := w.1.2.2
def ref (w : Job F) := w.2.1.1
def rem (w : Job F) := w.2.1.2
def payload (w : Job F) := w.2.2

def post (m : Msg F) : Job F := ((0,0,0),(Atlas.none F,0),m)
def later (F : Type) [Field F] (tag i j : ℕ) : Job F :=
  ((tag,i,j),(Atlas.none F,0),blank F)
def ask (F : Type) [Field F] (i j : ℕ) := later F 1 i j
def connect (F : Type) [Field F] (i j : ℕ) := later F 2 i j
def proc (i j : ℕ) (v : Ref F) (u : ℕ) : Job F := ((3,i,j),(v,u),blank F)
def pivot (F : Type) [Field F] (i j : ℕ) := later F 4 i j
def register (x : Head F) : Job F := ((5,0,0),(Atlas.none F,0),probe (x,emptyHead F))
def loan (F : Type) [Field F] (i j : ℕ) := later F 6 i j
def endJob (F : Type) [Field F] := post (blank F)
def output (s : State F X) (l : Queue F) (k : ℕ) (m : Msg F) : Out F X := (((s,l),k),m)
def st (x : Word F X) := x.1.1
def rest (x : Word F X) := x.1.2
def obj (x : Word F X) := heads (payload x.2) |>.1
def final (F : Type) [Field F] (k : ℕ) : Msg F := (emptyInfo F k,(blank F).2)
def endCall (F : Type) [Field F] := final F 11
def nextCall (F : Type) [Field F] := final F 10
def announce (x : Head F) : Msg F := (emptyInfo F 8,(probe (x,emptyHead F)).2)

def branch (s : State F X) (i j : ℕ) (r : Measure.Answer F) : Msg F :=
  (((9,Measure.row r,Measure.cut r),
    (Measure.reverse r,tip s i,((Measure.split r,tip s j),0,fun _ => Measure.coeff r))),
    (atId s i,atId s j),(((dsu s).2,fun _ => false),(emptyExtra F).2),
    ((0,0,0),(dsu s).1,Atlas.blank F))

end Front
end NR15.WP
