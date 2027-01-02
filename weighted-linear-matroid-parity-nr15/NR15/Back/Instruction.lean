import NR15.Back.Walk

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
variable {b₀ b₁ b₂ : State F X} {j₀ j₁ : Job F} {l₀ l₁ l₂ : List (Job F)}
  {book : List (Frame F)} {fr : Frame F} {hot₀ : Shape F} {w₀ : Word F X} {π : Queue F}
  {tariff : Rate (State F X)}

open Stack (put)
def augment (m : Msg F) (r : Shape F) : Msg F :=
  (m.1,heads m,((more m).1,(more m).2.1,r),reply m)

def table (m : Msg F) : Shape F := (more m).2.2
def pinOf (m : Msg F) : Union.Pin := ((reply m).2.1,(more m).1.1)
def major (m : Msg F) := ticket (heads m).1
def minor (m : Msg F) := ticket (heads m).2
def rev (m : Msg F) := (action m).1
def openNode (m : Msg F) := (action m).2.2.1.1
def enters (m : Msg F) := (action m).2.2.1.2
def multAt (m : Msg F) := (action m).2.2.2.2 0

def load (cfg : Settings F X) (c : Shape F) (x : Head F) :=
  if ticket x < cfg.high then fillHead x (c (ticket x)) else x

def firstAt (s : State F X) (m : Msg F) := main s.1.low s.1.high
  (load s.1 (table m) (heads m).1)

def current (s : State F X) (m : Msg F) :=
  let x := (Stack.front (frame s)).1
  if (frame s).1 = 0 then firstAt s m
  else if idOf x = major m then x else firstAt s m

def second (s : State F X) (m : Msg F) := sideCol s.1.high (heads m).2
def earlier (s : State F X) (m : Msg F) (d : Film F) : Job F :=
  let x := second s m
  let k := if enters m = 0 then 0 else s.1.width x
  walk ((pinOf m,k),x,d)

def later (s : State F X) (m : Msg F) (x d : Film F) : Job F :=
  walk ((pinOf m,s.1.width x),x,d)

def borrow (s : State F X) (m : Msg F) :=
  short (current s m) (two m)

def exactInput (s : State F X) (m : Msg F) : Diff F :=
  ((s.1.total,s.1.high),borrow s m,col (load s.1 (table m) (heads m).2),multAt m)

def shortcut (s : State F X) (m : Msg F) :=
  active (index s) (major m) || active (index s) (minor m)

def replace (s : State F X) (m : Msg F) (l : Queue F) : Out F X :=
  let i := major m
  let j := minor m
  let x := current s m
  let y := second s m
  let a := anchor (index s) i
  let b := anchor (index s) j
  let hi := WP.push (reserve (key x) x)
  let hj := WP.push (reserve (key y) y)
  let t := put (back F) l
  if active (index s) i then
    if active (index s) j then
      output (pause s 1)
        (put (post hj) (put (testPair a b) (put (back F) t))) 0 hi
    else output (pause s 1) (put (earlier s m a) (put (bindAt y a) t)) 0 hi
  else output (pause s 1) (put (later s m x b) t) 0 hj

def cutLeft (s : State F X) (m : Msg F) (l : Queue F) : Out F X :=
  let y := second s m
  if openNode m then
    output (suspend s (current s m,reserve (one m) y)) l 0 (WP.push (Atlas.take F (one m)))
  else
    let d := s.1.target y
    if idOf y < s.1.high then waiting s (put (bindAt y d) (put (later s m (borrow s m) d) l)) 0
    else waiting s (put (later s m (borrow s m) d) (put (bindAt y d) l)) 0

def cutRight (s : State F X) (m : Msg F) (l : Queue F) (d : Film F) (t : ℕ) : Out F X :=
  if openNode m then
    output (suspend s (d,reserve (one m) d)) l t (WP.push (Atlas.take F (one m)))
  else if visible d then
    let v := s.1.target d
    waiting s (put (earlier s m v) (put (bindAt (second s m) v) l)) t
  else waiting s l t

def right (z : Word F X) :=
  let w := exactInput (st z) (item z)
  cutRight (st z) (item z) (rest z) (delta w) (spent w / (st z).1.speed)

def branch (z : Word F X) :=
  if shortcut (st z) (item z) then replace (st z) (item z) (rest z)
  else if rev (item z) then cutLeft (st z) (item z) (rest z)
  else right z

def charge (z : Word F X) :=
  if shortcut (st z) (item z) then 0
  else if rev (item z) then 0
  else spent (exactInput (st z) (item z))

end Back
end NR15.WP
