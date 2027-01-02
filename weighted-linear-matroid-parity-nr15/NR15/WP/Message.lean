import NR15.WP.Retrieve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


/-- A ticket stays with the physical column whose slot supplies it,
while a new numerical name may be issued for a truncated value. -/
abbrev Head (F : Type) := (ℕ × ℕ) × Bool × Vector F
abbrev Duo (F : Type) := Head F × Head F
abbrev Extra (F : Type) := (Mem ℕ × Mem Bool) × Mem F × Mem (Vector F)
abbrev Reply (F : Type) := (ℕ × Result) × Atlas.Heap × Atlas.Journal F
abbrev Info (F : Type) := (ℕ × ℕ × ℕ) × Atlas.Action F
abbrev Msg (F : Type) := Info F × Duo F × Extra F × Reply F

def ticket (x : Head F) := x.1.1
def name (x : Head F) := x.1.2
def kind (x : Head F) := x.2.1
def col (x : Head F) := x.2.2
def op (m : Msg F) := m.1.1.1
def one (m : Msg F) := m.1.1.2.1
def two (m : Msg F) := m.1.1.2.2
def action (m : Msg F) := m.1.2
def heads (m : Msg F) := m.2.1
def more (m : Msg F) := m.2.2.1
def reply (m : Msg F) := m.2.2.2

def emptyHead (F : Type) [Field F] : Head F := ((0,0),false,empty F)
def emptyDuo (F : Type) [Field F] : Duo F := (emptyHead F,emptyHead F)
def emptyInfo (F : Type) [Field F] (i : ℕ) : Info F := ((i,0,0),Atlas.take F 0)
def emptyExtra (F : Type) [Field F] : Extra F :=
  ((fun _ => 0,fun _ => false),fun _ => 0,fun _ => empty F)
def emptyReply (F : Type) [Field F] : Reply F :=
  ((0,0,0),((fun _ => 0),Forest.zero),Atlas.blank F)

def blank (F : Type) [Field F] : Msg F := (emptyInfo F 0,emptyDuo F,emptyExtra F,emptyReply F)
def weld (F : Type) [Field F] (i j : ℕ) : Msg F :=
  (((1,i,j),Atlas.take F 0),(blank F).2)
def push (a : Atlas.Action F) : Msg F := (((2,0,0),a),(blank F).2)
def pop (F : Type) [Field F] : Msg F := (emptyInfo F 3,(blank F).2)
def probe (v : Duo F) : Msg F := (emptyInfo F 4,v,emptyExtra F,emptyReply F)
def beginRoot (F : Type) [Field F] (n : ℕ) : Msg F :=
  (((5,n,0),Atlas.take F 0),(blank F).2)
def quit (F : Type) [Field F] : Msg F := (emptyInfo F 6,(blank F).2)
def done (r : Reply F) : Msg F := (emptyInfo F 7,emptyDuo F,emptyExtra F,r)

def real (x : Msg F) := decide (op x ≠ 0)
def onward (x : Msg F) := decide (op x ≠ 7)
def relay (x : Msg F) := decide (op x ≠ 4) && decide (op x < 7)

theorem fixed_blank : Fixed F (fun _ : X => blank F) := by
  unfold blank emptyInfo emptyExtra emptyDuo emptyHead emptyReply
  unfold Atlas.blank Atlas.take Atlas.direct Forest.zero empty
  circuit
theorem fixed_real : Fixed F (real (F:=F)) := by circuit
theorem fixed_onward : Fixed F (onward (F:=F)) := by circuit
theorem fixed_relay : Fixed F (relay (F:=F)) := by circuit

end NR15.WP
