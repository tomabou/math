import NR53.PeelAll
import NR53.NextCost
import NR53.FuseNode

/-! Pseudocode for one step with a stack per axis. The two
rectangle passes access individual contacts. All stored data are
array handles or single scalars. The old matrix remains immutable. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge
variable {F : Type} [Field F] {n : ℕ}
variable [DecidableEq F]

abbrev Cabinet (F : Type) := Packet F × Mem (Pile F)
abbrev Marked (F : Type) := Mem (Bool × Pile F)
abbrev Mid (F : Type) := Packet F × Marked F

def blankPile (F : Type) [Field F] : Pile F :=
  (0,0,fun _ => (0,0,0,((0,0),(fun _ => 0),(fun _ _ => 0),fun _ => 0),0,0,0))

def limitOf (t : ℕ) (h : Pile F) := if h.1 = 0 then t else h.1
def armed (x : Cabinet F) : Drive F :=
  let y := x.1.1
  (y.1,y.2.1,y.2.2.1,tab 0 y.1.1.1.1 (fun i => limitOf y.2.2.1 (x.2 i)))

def scatter (a : ℕ → ℕ) (k : ℕ) :=
  scan (fun _ => false) (fun i b => store b (a i) true) k

theorem scatter_at (a : ℕ → ℕ) (k j : ℕ) :
    scatter a k j = true ↔ ∃ i < k, a i = j := by
  induction k with
  | zero => simp [scatter,scan]
  | succ k ih =>
    change store (scatter a k) (a k) true j = true ↔ _
    rw [store,Nat.exists_lt_succ_right]
    split <;> grind

def badMark (x : Data F) (z : MapData F) (i : ℕ) :=
  if x.2.1 i = pinAt x z i ∧ factorAt z i = 0 then x.1.1 else pinAt x z i

def blocked (x : Data F) (z : MapData F) := scatter (badMark x z) x.1.1

def install (deny : Mem Bool) (x : Data F) (z : MapData F) (t : ℕ) (i : ℕ) (g : Pile F) : Bool × Pile F :=
  if wideAt z i then (false,if deny (pinAt x z i)
    then Pile.add g t (x.2.1 i) (factorAt z i) x i
    else Pile.resize g (longer g.1 t))
  else if rateAt z i = 0 then (false,g)
  else (decide (0 < g.1) && decide (g.1 = t),Pile.resize g (g.1-t))

def shiftAll (x : Cabinet F) (z : MapData F) (t : ℕ) : Mid F :=
  let u := x.1.1.1.1
  (send x.1 z t,tab (false,blankPile F) u.1.1 (fun i => install (blocked u z) u z t i (x.2 i)))

def scaleBack (a : Marked F) (i : ℕ) : F :=
  if (a i).1 then (Pile.top (a i).2).2.2.1 else 0

def fromInside (x : Data F) (a : Marked F) (i j : ℕ) :=
  if (a i).1 then
    if x.2.1 i = x.2.1 j then edge (Pile.top (a i).2).2.2.2 i j else 0
  else 0

def undoAt (x : Data F) (a : Marked F) (i j : ℕ) :=
  fromInside x a i j +
    (edge x i j + scaleBack a j * edge x i (x.2.1 j) +
      scaleBack a i * (edge x (x.2.1 i) j +
        scaleBack a j * edge x (x.2.1 i) (x.2.1 j)))

def undoRow (x : Data F) (a : Marked F) (v : Mem F) (i : ℕ) :=
  v i + scaleBack a i * v (x.2.1 i)

def fromPin (x : Data F) (a : Marked F) (i : ℕ) :=
  if (a i).1 then (Pile.top (a i).2).2.1 else x.2.1 i

def rebuilt (x : Data F) (a : Marked F) : Data F :=
  (x.1,tab 0 x.1.1 (fromPin x a),rectangle x.1.2 x.1.1 (undoAt x a),
    tab 0 x.1.1 (undoRow x a x.2.2.2))

def popAt (a : Marked F) (i : ℕ) :=
  if (a i).1 then Pile.pop (a i).2 else (a i).2

def restoreAll (w : Mid F) : Cabinet F :=
  let x := w.1.1.1.1
  let a := w.2
  ((((rebuilt x a,w.1.1.1.2),w.1.1.2),w.1.2.1,
    rectangle w.1.2.1 x.1.1 (fun i => undoRow x a (w.1.2.2 i))),
    tab (blankPile F) x.1.1 (popAt a))

def climb (x : Cabinet F) :=
  let a := travel (armed x)
  shiftAll x a.1 a.2

def tick (x : Cabinet F) :=
  if x.1.1.2.2.1 = 0 then x else restoreAll (climb x)

/-! Individual scalar, pointer and array actions of one step. -/
section
variable {X : Type} {a : X → Marked F} {g : X → Pile F} {x : X → Data F}
  {z : X → MapData F} {v : X → Mem F} {t i j : X → ℕ}

theorem blank_cost : Fixed F (fun _ : X => blankPile F) := by
  have w : Fixed F (fun _ : X => (((0,0),(fun _ => 0),(fun _ _ => 0),fun _ => 0) : Data F)) :=
    ((Fixed.num 0).pair (.num 0)).pair ((Fixed.num 0).empty.pair
      ((Fixed.lit 0).empty.empty.pair (Fixed.lit 0).empty))
  have t : Fixed F (fun _ : X => ((0:ℕ),(0:ℕ),(0:F))) :=
    (Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0))
  exact (Fixed.num 0).pair ((Fixed.num 0).pair
    (((Fixed.num 0).pair ((Fixed.num 0).pair ((Fixed.lit 0).pair (w.pair t)))).empty))

theorem top_cost (u : Fixed F g) : Fixed F (fun k => Pile.top (g k)) := by
  have h := u.snd.snd.get (u.snd.fst.dec (.num 1))
  exact h.fst.pair (h.snd.fst.pair (h.snd.snd.fst.pair h.snd.snd.snd.fst))

theorem prefix_cost (u : Fixed F g) (r : Fixed F t) :
    Fixed F (fun k => Pile.prefixAt (g k) (t k)) :=
  Fixed.by_test (r.eq (.num 0)) ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))
    (u.snd.snd.get (r.dec (.num 1))).snd.snd.snd.snd

theorem accumulate_cost {b : X → F} (u : Fixed F g) (l : Fixed F i) (r : Fixed F j)
    (c : Fixed F b) : Fixed F (fun k => Pile.accumulate (g k) (i k) (j k) (b k)) := by
  have p := prefix_cost u u.snd.fst
  exact (p.fst.inc u.fst).pair ((p.snd.fst.inc (Fixed.by_test (l.eq r) u.fst (.num 0))).pair
    (p.snd.snd.add c))

theorem pickPin_cost (w : Fixed F x) (h : Fixed F z) (b : Fixed F i) :
    Fixed F (fun k => pinAt (x k) (z k) (i k)) :=
  (wide_at_cost h b).branch (mark_cost h b) (w.snd.fst.get b)

theorem badMark_cost (w : Fixed F x) (h : Fixed F z) (b : Fixed F i) :
    Fixed F (fun k => badMark (x k) (z k) (i k)) := by
  have y := pickPin_cost w h b
  apply Fixed.by_test _ w.fst.fst y
  exact (((w.snd.fst.get b).eq y).both (factor_cost h b).isZero).congr (by intro k;simp)

theorem install_cost {deny : X → Mem Bool} (s : Fixed F deny) (w : Fixed F x) (h : Fixed F z) (r : Fixed F t)
    (b : Fixed F i) (f : Fixed F g) :
    Fixed F (fun k => install (deny k) (x k) (z k) (t k) (i k) (g k)) := by
  have o := accumulate_cost f b (w.snd.fst.get b) (factor_cost h b)
  have c := f.fst.pair ((w.snd.fst.get b).pair ((factor_cost h b).pair (w.pair o)))
  have e := r.pair ((f.snd.fst.inc (.num 1)).pair (f.snd.snd.put f.snd.fst c))
  have m : Fixed F (fun k => longer (g k).1 (t k)) :=
    Fixed.by_test (f.fst.eq (.num 0)) (.num 0) (f.fst.inc r)
  exact (wide_at_cost h b).branch ((Fixed.bit false).pair
    ((s.get (pickPin_cost w h b)).branch e (m.pair f.snd)))
    (.by_test ((rate_cost h b).sameInt (.int 0)) ((Fixed.bit false).pair f)
      ((((Fixed.num 0).lt f.fst).both (f.fst.eq r)).pair ((f.fst.dec r).pair f.snd)))

theorem pop_cost (w : Fixed F a) (b : Fixed F i) :
    Fixed F (fun k => popAt (a k) (i k)) := by
  have f := w.get b
  exact f.fst.branch ((top_cost f.snd).fst.pair ((f.snd.snd.fst.dec (.num 1)).pair
    f.snd.snd.snd)) f.snd

theorem fromPin_cost (w : Fixed F x) (u : Fixed F a) (b : Fixed F i) :
    Fixed F (fun k => fromPin (x k) (a k) (i k)) :=
  (u.get b).fst.branch (top_cost (u.get b).snd).snd.fst (w.snd.fst.get b)

theorem scaleBack_cost (u : Fixed F a) (b : Fixed F i) :
    Fixed F (fun k => scaleBack (a k) (i k)) :=
  (u.get b).fst.branch (top_cost (u.get b).snd).snd.snd.fst (.lit 0)

theorem fromInside_cost (w : Fixed F x) (u : Fixed F a) (b : Fixed F i) (c : Fixed F j) :
    Fixed F (fun k => fromInside (x k) (a k) (i k) (j k)) :=
  (u.get b).fst.branch (.by_test ((w.snd.fst.get b).eq (w.snd.fst.get c))
    (edge_cost (top_cost (u.get b).snd).snd.snd.snd b c) (.lit 0)) (.lit 0)

theorem undoAt_cost (w : Fixed F x) (u : Fixed F a) (b : Fixed F i) (c : Fixed F j) :
    Fixed F (fun k => undoAt (x k) (a k) (i k) (j k)) := by
  have e := w.snd.fst.get b
  have f := w.snd.fst.get c
  have h := scaleBack_cost u c
  exact (fromInside_cost w u b c).add
    (((edge_cost w b c).add (h.mul (edge_cost w b f))).add
      ((scaleBack_cost u b).mul ((edge_cost w e c).add (h.mul (edge_cost w e f)))))

theorem undoRow_cost (w : Fixed F x) (u : Fixed F a) (l : Fixed F v) (b : Fixed F i) :
    Fixed F (fun k => undoRow (x k) (a k) (v k) (i k)) :=
  (l.get b).add ((scaleBack_cost u b).mul (l.get (w.snd.fst.get b)))

end

end NR53.Front
