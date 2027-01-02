import NR15.Entry.Counter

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

open Back (Film Shape Index Job idOf key lazy fillHead)
open Line
namespace Batch
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}
variable {P₀ : Type} {fuel : P₀} {rate₀ δ : ℝ}
  {m₀ m₁ m₂ : Msg F} {G₀ G₁ G₂ : Finset ℕ}
  {z₀ z₁ z₂ : Z × Hub F}
open Pass (Cache CacheChan warmTable pairAt loadCost storeAt openOne reserveHot)


abbrev Mode := Bool × Bool
def warm : Mode := (true,false)
def left : Mode := (false,false)
def right : Mode := (false,true)
abbrev Params := Mode × ℕ × ℕ × Rows
def params (J : Zone D₀ X) (m : Mode) : Params := (m,D₀.cut,M.scale,J.cfg.total)

def low (v : Params) := v.2.1
def width (v : Params) (b : Bool) := (side v.2.2.2 b).1
def delay (v : Params) (b : Bool) := width v b / v.2.2.1 + 1
def addr (x : Msg F) := ticket (heads x).1
def inkAt (x : Msg F) := kind (heads x).1
def firstFlag (x : Msg F) := (action x).1
def secondFlag (x : Msg F) := (action x).2.2.1.1

def named (m : Msg F) : Msg F := (((8,0,0),action m),m.2)
def attach (m : Msg F) (v : Vector F) : Msg F :=
  (m.1,(fillHead (heads m).1 v,(heads m).2),m.2.2)

def swap (m : Msg F) (x : Head F) : Msg F :=
  (((12,0,0),(secondFlag m,0,Atlas.direct F 0)),((heads m).2,x),(WP.blank F).2.2)
def select (v : Params) (m : Msg F) :=
  if v.1.1 then decide (op m = 8) else
    decide (op m = 12) && firstFlag m && decide (low v ≤ addr m)

def freshAt (v : Params) (bits : Mem Bool) (m : Msg F) :=
  select v m && !(bits (addr m))

abbrev Marks (P₀ : Type) := Params × P₀ × Mem Bool
abbrev Page (F : Type) := Params × Shape F

def mark (s : Marks P₀) (m : Msg F) : (Marks P₀ × ℕ) × Msg F :=
  if freshAt s.1 s.2.2 m then
    (((s.1,s.2.1,store s.2.2 (addr m) true),delay s.1 (inkAt m)),named m)
  else ((s,0),if op m = 8 then WP.blank F else m)

def fetch (s : Page F) (m : Msg F) :=
  if op m = 8 then store s.2 (addr m) (col (heads m).1) else s.2

def read (v : Params) (a : Shape F) (m : Msg F) :=
  let x := (heads m).1
  if addr m < low v then fillHead x (empty F)
  else if firstFlag m then fillHead x (a (addr m)) else x

def existsAt (v : Params) (x : Head F) :=
  decide (ticket x < low v) || (decide (0 < lo (col x)) && decide (lo (col x) ≤ low v))

def pushRight (v : Params) (a : Shape F) (m : Msg F) :=
  let x := read v a m
  if v.1.2 then probe ((heads m).2,x)
  else if existsAt v x then swap m x else weld F (name x) (name (heads m).2)

def relayAt (v : Params) (a : Shape F) (m : Msg F) :=
  if v.1.1 then
    if op m = 8 then WP.blank F else if op m = 9 then Back.augment m a else m
  else if decide (op m = 8) || decide (op m = 12) then pushRight v a m else m

def receive (s : Page F) (m : Msg F) : (Page F × ℕ) × Msg F :=
  let d := fetch s m
  (((s.1,d),0),relayAt s.1 d m)

def render (f : Bool → ℕ → Vector F) (m : Msg F) :=
  if op m = 8 then attach m (f (inkAt m) (addr m)) else m

theorem fixed_mark :
    Fixed F (fun a : Marks P₀ × Msg F => mark a.1 a.2) := by circuit

theorem fixed_receive :
    Fixed F (fun a : Page F × Msg F => receive a.1 a.2) := by
  have c : Fixed F (fun a : Page F × Msg F => fetch a.1 a.2) := by circuit
  have e : Fixed F (fun a : Params × Shape F × Msg F => relayAt a.1 a.2.1 a.2.2) := by circuit
  exact ((Fixed.var.fst.fst.pair c).pair (.num 0)).pair
    ((Fixed.var.fst.fst.pair (c.pair Fixed.var.snd)).seq e)

end Batch
end NR15.WP
