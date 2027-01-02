import NR15.Run.Mux

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

variable {f : X → Bool} {need : S → Bool} {blank : X} {nilY : Y}

variable {p₀ : Act S X}

variable {cmd : Command S X Y} {env : Setting S X Y} {d₀ : Mem S}
  {tag : X → Bool}

variable {port : Port Z X} {r₀ r₁ r₂ : Z}
  {ans : Z → X → Prop}

abbrev Stack (Y : Type) := ℕ × Mem Y
namespace Stack
variable {idle : Y} {l₀ : List Y}

def empty (val : Y) : Stack Y := (0,fun _ => val)
def put (y : Y) (x : Stack Y) : Stack Y := (x.1+1,store x.2 x.1 y)
def ready (x : Stack Y) := decide (x.1 = 0)
def front (x : Stack Y) := x.2 (x.1-1)
def pop (e : Y) (x : Stack Y) : Stack Y := (x.1-1,store x.2 (x.1-1) e)

def repr (e : Y) : List Y → Stack Y
  | [] => empty e
  | y::l => put y (repr e l)

@[simp] theorem size (e : Y) (u : List Y) : (repr e u).1 = u.length := by
  induction u with
  | nil => rfl
  | cons a l ih => simp [repr,put,ih]

theorem extra (e : Y) (u : List Y) (t : (repr e u).1 ≤ k) : (repr e u).2 k = e := by
  induction u with
  | nil => rfl
  | cons a l ih =>
    change (repr e l).1+1 ≤ k at t
    simp only [repr,put,store_other _ _ (show k ≠ (repr e l).1 by omega)]
    exact ih (by omega)

@[simp] theorem get_put (y : Y) (x : Stack Y) : front (put y x) = y := by
  simp [front,put]

@[simp] theorem remove (e a : Y) (l : List Y) : pop e (put a (repr e l)) = repr e l := by
  apply Prod.ext
  · rfl
  funext j
  by_cases m : j = (repr e l).1
  · subst j
    change store _ _ e _ = _
    rw [extra e l le_rfl]
    simp [put]
  change store (store _ _ _) (repr e l).1 _ _ = _
  rw [store_other _ _ m,store_other _ _ m]

@[simp] theorem ready_put (a : Y) (l : Stack Y) : ready (put a l) = false := by
  simp [ready,put]

@[simp] theorem ready_nil (e : Y) : ready (empty e) = true := rfl

end Stack

abbrev Session (S Y : Type) := S × Stack Y
abbrev Out (S X Y : Type) := (Session S Y × ℕ) × X
abbrev Inside (S Y : Type) := Session S Y × Y

structure Robot (F S X Y : Type) [Field F] [DecidableEq F] where
  eof : Y
  knows : Fixed F (fun _ : Session S Y => eof)
  idle : X
  sends : Fixed F (fun _ : Session S Y => idle)
  enter : S × X → Out S X Y
  use : S × X → ℕ
  init : Quick F use enter
  tick : Inside S Y → Out S X Y
  price : Inside S Y → ℕ
  pay : Quick F price tick

namespace Robot
variable (d : Robot F S X Y)

def wants (v : Session S Y) := Stack.ready v.2
def readIn (w : Session S Y × X) := (w.1.1,w.2)
def readOwn (w : Session S Y × X) := ((w.1.1,Stack.pop d.eof w.1.2),Stack.front w.1.2)
def ready (w : Session S Y × X) := wants w.1
def update (w : Session S Y × X) :=
  if ready w then d.enter (readIn w) else d.tick (d.readOwn w)
def time (w : Session S Y × X) :=
  if ready w then d.use (readIn w) else d.price (d.readOwn w)

theorem quick_own : Fixed F (d.readOwn) := by
  have p := d.knows
  let j := Fixed.var (F:=F) (X:=Session S Y × X)
  exact (j.fst.fst.pair ((j.fst.snd.fst.dec (.num 1)).pair
    (j.fst.snd.snd.put (j.fst.snd.fst.dec (.num 1)) (j.fst.seq p)))).pair
    (j.fst.snd.snd.get (j.fst.snd.fst.dec (.num 1)))

def gear : Gear F (Session S Y) X X where
  need := wants
  ready := by circuit
  update := d.update
  limit := d.time
  pay := Quick.choice (by circuit) (d.init.compose (by circuit)) (d.pay.compose d.quick_own)
  write := echo _ _ d.idle
  issue := bill_echo _ _ _ d.sends

end Robot

end Flow

end NR15.Run
