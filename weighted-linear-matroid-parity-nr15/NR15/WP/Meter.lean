import NR15.WP.Audit
import NR15.Run.Mux
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Source
open Atlas
variable {x₁ x₂ : Head F} {pair : Duo F} {msg : Msg F}
  {p q o : Atlas R V A} {rows : Rows}

abbrev Params := (ℕ × ℕ) × Rows
abbrev State (F : Type) := Params × Bool × Reply F
abbrev Args (F : Type) := State F × Msg F
abbrev Output (F : Type) := (State F × ℕ) × Msg F

def need (z : State F) := !z.2.1
def top (a : Args F) := a.1.1
def depth (a : Args F) := (top a).1.1
def batch (a : Args F) := (top a).1.2
def strip (a : Args F) := (top a).2
def info (a : Args F) := a.1.2.2
def root (a : Args F) := (info a).1.1
def heap (a : Args F) := (info a).2.1
def book (a : Args F) := (info a).2.2
def pairAt (a : Args F) := heads a.2
def key₁ (a : Args F) := name (pairAt a).1
def key₂ (a : Args F) := name (pairAt a).2

def needed (a : Args F) : Bool := (need a.1 && decide (op a.2 = 4)) &&
  decide (Heap.label (depth a) (heap a) (key₁ a) ≠ Heap.label (depth a) (heap a) (key₂ a))

def altered (a : Args F) : Reply F :=
  let p := a.2
  let d := info a
  let k := op p
  if k = 1 then (d.1,Heap.join (depth a) (heap a) (one p) (two p),book a)
  else if k = 2 then (d.1,heap a,Atlas.put (action p) (book a))
  else if k = 3 then (d.1,heap a,(book a).1-1,(book a).2)
  else if k = 5 then ((one p,0,0),d.2)
  else if k = 6 then ((0,0,0),d.2)
  else d

def monitor (a : Args F) : Output F :=
  if need a.1 then (((top a,decide (op a.2 = 6),altered a),0),WP.blank F)
  else ((a.1,0),done (info a))

def cost (a : Args F) := charge (strip a) (pairAt a)
def offset (a : Args F) := cost a / batch a + 1

def respond (v : Args F × Result) : Output F :=
  let a := v.1
  let w := v.2
  let z := if w.2 = 0 then
      (false,(info a).1,Heap.join (depth a) (heap a) (key₁ a) (key₂ a),book a)
    else (true,(root a,w),heap a,book a)
  (((top a,z),offset a),WP.blank F)

def update (a : Args F) :=
  if needed a then respond (a,test (strip a) (pairAt a)) else monitor a

def toll (a : Args F) := if needed a then depth a + cost a else depth a

theorem quick_needed : Quick F (depth (F:=F)) needed := by
  unfold needed Heap.label; quick

theorem quick_altered : Quick F (depth (F:=F)) altered := by
  unfold altered Heap.join Heap.label; quick

theorem quick_monitor : Quick F (depth (F:=F)) monitor := by
  let m := fun x : Args F × Reply F =>
    if need x.1.1 then (((top x.1,decide (op x.1.2 = 6),x.2),0),WP.blank F)
    else ((x.1.1,0),done (info x.1))
  exact ((Quick.fixed _ Fixed.var).pair quick_altered).thenFixed
    (show Fixed F m by unfold m; circuit)

theorem quick_respond : Quick F (fun x : Args F × Result => depth x.1) respond := by
  unfold respond Heap.join Heap.label;quick

end Source
end NR15.WP
