import GMP.Time.Search.MiniSample

/-!
# The two cut endpoints and four path endpoints
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def inside (e : Ends) (y : ℕ) := e.1 ≤ y ∧ y < e.2

def across (e f : Ends) := different (inside e f.1) (inside e f.2)

def parity (x y : Sample) :=
  different (across (interval x) (first y)) (across (interval x) (second y))

def agrees (x y : Sample) :=
  shares (Label pointType) (Label handled) x y ∧
    (shares (Label pointType) (Label required) x y ↔ parity x y)

def edge (x y : Sample) := agrees x y ∧ ¬shares (Label inherited) (Label inherited) x y

namespace Sensor

variable {E A : Type} {P : Allows E} {R S : Predicate E}

def adjust (u : Sensor E A P R) (e : ∀ x y, R x y ↔ S x y) : Sensor E A P S where
  scalar := u.scalar
  cell := u.cell
  fresh := u.fresh
  add := u.add
  checkedFresh := u.checkedFresh
  checkedAdd := u.checkedAdd
  price := u.price
  ok := u.ok
  reads := by
    intro k n z b q
    exact (u.reads q).congr fun i _ j _ =>
      and_congr_right fun _ => and_congr_right fun _ => e _ _
  init := u.init
  step := u.step

def compareEnd (v w : Sample → ℕ) (r : View Bit v) (s : View Bit w) :
    Sensor Sample Cuts Allowed (fun a b => v a < w b + 1) :=
  compareKeys Allowed sample_scalar v (fun x => w x+1)
    (fun e => Cost.bind (Cost.add (w e) 1) fun i => ret (v e,i))
    (Expr.bind (p:=fun e => Cost.add (w e) 1) (q:=fun z : Sample × ℕ => ret (v z.1,z.2))
      (.idx .add s (.lit .index 1)) (.value (.pair .index .index) (.pair (.comp (.fst .arg) r) (.snd .arg))))
    2 (fun _ => rfl)

abbrev BoundState := Pair Cuts Cuts
abbrev CrossingState := Pair BoundState BoundState
abbrev ParityState := Pair CrossingState CrossingState
abbrev AgreementState := Pair Traits (Pair Traits ParityState)
abbrev EdgeState := Pair AgreementState Traits

def testEnd (w : Sample → ℕ) (s : View Bit w) :
    Sensor Sample BoundState Allowed (fun x y => inside (interval x) (w y)) := by
  let a := compareEnd (fun x => (interval x).1) w (.fst (.fst (.fst .arg))) s
  let b := compareEnd (fun x => (interval x).2) w (.snd (.fst (.fst .arg))) s
  apply (combine a b Operator.subtract).adjust
  intro x y
  unfold inside
  omega

def testPair (w : Sample → Ends) (s : View Bit w) :
    Sensor Sample CrossingState Allowed (fun x y => across (interval x) (w y)) :=
  combine (testEnd (fun x => (w x).1) (.fst s)) (testEnd (fun x => (w x).2) (.snd s))
    Operator.parity

def secondTest : Sensor Sample ParityState Allowed parity :=
  combine (testPair first (.fst (.snd (.fst .arg)))) (testPair second (.snd (.snd (.fst .arg))))
    Operator.parity

def agreement : Sensor Sample AgreementState Allowed agrees := by
  let responsible := leftTags.sensor maskTags sample_scalar
  let target := leftTags.sensor targetTags sample_scalar
  apply (combine responsible (combine target secondTest Operator.parity) Operator.subtract).adjust
  intro x y
  unfold agrees different
  exact and_congr_right fun _ => not_not

def adjacency : Sensor Sample EdgeState Allowed edge :=
  combine (f:=fun p q => p ∧ ¬q) agreement (ageTags.sensor ageTags sample_scalar) Operator.subtract

end Sensor

end GMP.Search.Mini

