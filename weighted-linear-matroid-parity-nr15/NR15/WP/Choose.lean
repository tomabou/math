import NR15.WP.Preload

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

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

def testData (s : State F X) (a b : ℕ) (f : Ref F) (u : ℕ) : Measure.Args F X :=
  let μ := panel s (tone s a)
  ((((μ,min u μ.1),(depth s,(dsu s).1,b),board s,f),target s b),first s,tip s b)

def input (x : Word F X) :=
  testData (st x) (larger x.2) (earlier x.2) (ref x.2) (rem x.2)

def children (a b : ℕ) (f : Ref F) (r : Measure.Answer F) (L : Queue F) :=
  let l := put (post (endCall F)) L
  let i := Measure.row r
  let j := ask F i b
  let t := post (nextCall F)
  if Measure.split r then
    if Measure.reverse r then put j (put t (put (repeatJob a i f (Measure.left r)) l))
    else put (repeatJob a i (Measure.child r) (Measure.left r)) (put t (put j l))
  else l

def due (u : ℕ) (r : Measure.Answer F) := (u+1+2*Measure.extra r) - Measure.left r
def write (s : State F X) (a b : ℕ) (f : Ref F) (u : ℕ) (L : Queue F) (r : Measure.Answer F) :=
  output s (put (post (branch s a b r)) (children a b f r L))
    (due (min u (weight s a)) r / rate s)
    (if Measure.coeff r = 0 then blank F else warm s b)

def wrap (x : Word F X × Measure.Answer F) :=
  write (st x.1) (larger x.1.2) (earlier x.1.2) (ref x.1.2) (rem x.1.2) (rest x.1) x.2

def resolve (v : Sensor F X) (x : Word F X) := wrap (x,Measure.run v (input x))
def charge (v : Sensor F X) (x : Word F X) := Measure.cost v (input x)

theorem quick_resolve (v : Sensor F X) :
    Quick F (charge v) (resolve v) :=
  (Measure.quick_run v).use
    (show Fixed F (input (F:=F) (X:=X)) by circuit)
    (show Fixed F (wrap (F:=F) (X:=X)) by circuit)

theorem due_limit (v : Sensor F X) (x : Measure.Args F X) (l : x.1.1.1.2 ≤ x.1.1.1.1.1) :
    let w := due x.1.1.1.2 (Measure.run v x)
    Measure.work v x ≤ w ∧ w ≤ 3*x.1.1.1.1.1+3 := by
  have h := Measure.work_amort v x
  have i := Measure.extra_eq v x
  unfold due
  split at i <;> omega

def widest (p : Mode X) := max p.2.1.1.1 p.2.1.2.1
theorem panel_width (s : State F X) (β : Bool) :
    (panel s β).1 ≤ widest s.1 := by
  cases β
  · exact le_max_right _ _
  exact le_max_left _ _

end Front
end NR15.WP
