import NR15.WP.Front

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

def refund (F : Type) [Field F] := post (WP.pop F)
def give (s : State F X) (i : ℕ) := post (WP.push (remember s i))
def warm (s : State F X) (i : ℕ) :=
  if first s ≤ i then if i < limit s then announce (atId s i) else blank F else blank F

def startPair (s : State F X) (i j a b : ℕ) (l : Queue F) : Out F X :=
  if a = b then output s l 0 (blank F)
  else
    let u := max a b
    let v := min a b
    let L := put (connect F u v) (put (refund F) (put (refund F) l))
    let M := put (proc u v (target s u) (weight s u)) L
    output s (put (give s i) (put (give s j) M)) 0 (warm s u)

def openPair (x : Word F X) :=
  let s := st x
  let i := larger x.2
  let j := earlier x.2
  startPair s i j (minId s i) (minId s j) (rest x)

def closePair (x : Word F X) :=
  let s := st x
  let i := larger x.2
  let j := earlier x.2
  output (merge s i j) (rest x) 0 (WP.weld F (keyAt s i) (keyAt s j))

def repeatJob (a i : ℕ) (r : Ref F) (u : ℕ) : Job F :=
  ((4,a,i),(r,u),blank F)

def nested (s : State F X) (a i : ℕ) (r : Ref F) (u b : ℕ) (l : Queue F) :=
  output s (put (proc a b r u) (put (refund F) l)) 0 (WP.push (remember s i))

def openChild (x : Word F X) :=
  let j := earlier x.2
  nested (st x) (larger x.2) j (ref x.2) (rem x.2) (minId (st x) j) (rest x)

def passive (x : Word F X) := output (st x) (rest x) 0 (payload x.2)

def initial (x : State F X × Msg F) :=
  let l := Stack.empty (endJob F)
  if op x.2 = 4 then
    let a := (heads x.2).1
    let b := (heads x.2).2
    let j := ask F (ticket a) (ticket b)
    output x.1 (put (register a) (put (register b) (put j l))) 0 (blank F)
  else output x.1 l 0 x.2

theorem fixed_initial : Fixed F (initial (F:=F) (X:=X)) := by circuit

theorem quick_openPair : Quick F (fun x : Word F X => depth (st x)) openPair := by
  let p (x : Word F X) := (minId (st x) (larger x.2),minId (st x) (earlier x.2))
  have j : Quick F (fun x : Word F X => depth (st x)) p := by
    unfold p minId lead Union.get Union.key Heap.label;quick
  let o (x : Word F X × ℕ × ℕ) := startPair (st x.1) (larger x.1.2) (earlier x.1.2)
    x.2.1 x.2.2 (rest x.1)
  exact ((Quick.fixed _ Fixed.var).pair j).thenFixed (show Fixed F o by unfold o;circuit)

theorem quick_closePair : Quick F (fun x : Word F X => depth (st x)) closePair := by
  exact quick_link.use (show Fixed F (fun x : Word F X =>
    (depth (st x),dsu (st x),larger x.2,earlier x.2)) by circuit)
    (show Fixed F (fun x : Word F X × Pin =>
      output ((st x.1).1,x.2,cell (st x.1)) (rest x.1) 0
        (WP.weld F (keyAt (st x.1) (larger x.1.2)) (keyAt (st x.1) (earlier x.1.2)))) by circuit)

theorem quick_openChild : Quick F (fun x : Word F X => depth (st x)) openChild := by
  exact quick_lead.use
    (show Fixed F (fun x : Word F X => (depth (st x),dsu (st x),earlier x.2)) by circuit)
    (show Fixed F (fun x : Word F X × ℕ => nested (st x.1) (larger x.1.2) (earlier x.1.2)
      (ref x.1.2) (rem x.1.2) x.2 (rest x.1)) by circuit)

end Front
end NR15.WP
