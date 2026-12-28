import GMP.Near.Vista.Inputs

/-!
# Scalar routines with a fixed number of coordinate requests

The parameter `H` bounds one coordinate request on the particular date.
Other operations have a constant uniform bound. Borrowing a reference,
using it, and restoring it does not allocate a copy.
-/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


variable {X Y U : Type} {a b : ℕ}

def Budget (i : Inputs E F) (e : E) (H : ℕ) :=
  ∀ q, (F.coordinates.run ((i.day.split e).2,q)).2 ≤ H

structure Script (p : X → ℕ → Prop) (a : ℕ) (f : X → Y) where
  run : X → Run Y
  checked : Checked Bit (fun x => keep x (run x))
  value : ∀ x, (run x).1 = f x
  time : ∃ C, ∀ x H, p x H → (run x).2 ≤ C+a*H

namespace Script

variable {p : X → ℕ → Prop} {f : X → Y} {g : X × Y → Z} {z : X → U}

def fixed (p : X → ℕ → Prop) (u : Formula Bit f) : Script p 0 f where
  run x := Cost.bind (u.run x) ret
  checked := .bind u.check (.value .arg)
  value x := u.value x
  time := by
    obtain ⟨C,h⟩ := u.bounded
    refine ⟨C+1,fun x H _ => ?_⟩
    simp only [Cost.bind,ret,Nat.zero_mul,Nat.add_zero]
    exact Nat.add_le_add_right (h x) _

def pair (x : Script p a f) (y : Script p b z) : Script p (a+b) (fun w => (f w,z w)) where
  run := Fixed.both x.run y.run
  checked := checkedBoth x.checked y.checked
  value w := by simp only [Fixed.both,Cost.bind,x.value,y.value,ret]
  time := by
    obtain ⟨A,h⟩ := x.time
    obtain ⟨B,k⟩ := y.time
    refine ⟨A+B+2,fun w H ok => ?_⟩
    simp only [Fixed.both,Cost.bind,ret,Nat.add_mul]
    have := h w H ok
    have := k w H ok
    omega

def bind (x : Script p a f) (y : Script (fun w => p w.1) b g) :
    Script p (a+b) (fun w => g (w,f w)) where
  run := Fixed.pass x.run y.run
  checked := checkedPass x.checked y.checked
  value w := by simp only [Fixed.pass,Cost.bind,x.value,y.value]
  time := by
    obtain ⟨A,h⟩ := x.time
    obtain ⟨B,k⟩ := y.time
    refine ⟨A+B+1,fun w H ok => ?_⟩
    simp only [Fixed.pass,Cost.bind,Nat.add_mul]
    have := h w H ok
    have := k (w,(x.run w).1) H ok
    omega

def after (x : Script p a f) (y : Formula Bit g) :
    Script p a (fun w => g (w,f w)) := x.bind (Script.fixed _ y)

def focus (v : Focus U X) (x : Script p a f) :
    Script (fun w => p (v.split w).2) a (fun w => f (v.split w).2) where
  run w := x.run (v.split w).2
  checked := checkedFocus v.split_ok v.join_ok v.restore x.checked
  value _ := x.value _
  time := by
    obtain ⟨A,h⟩ := x.time
    exact ⟨A,fun _ => h _⟩

def pick {q : Y → ℕ → Prop} {h : Y × Z → U} (v : Focus X Y)
    (x : Script (fun w => q w.1) a h) {u : X → Z} (s : Scalar Bit Z) (r : View Bit u) :
    Script (fun w => q (v.split w).2) a (fun w => h ((v.split w).2,u w)) where
  run w := x.run ((v.split w).2,u w)
  checked := by
    have in₁ := Move.comp (.save s r) (.comp (.split v.split_ok .arg) .assoc)
    have out₁ := Move.comp .unassoc (.split v.join_ok .arg (Z := Z))
    have checked := checkedFocus in₁ (Move.comp out₁ .fst) (fun w => v.restore w) x.checked
    exact checked
  value _ := x.value _
  time := by
    obtain ⟨A,h⟩ := x.time
    exact ⟨A,fun w => h ((v.split w).2,u w)⟩

def weaken (x : Script p a f) (q : X → ℕ → Prop) (le : ∀ w H, q w H → p w H) :
    Script q a f := by
  refine ⟨x.run,x.checked,x.value,?_⟩
  obtain ⟨C,h⟩ := x.time
  exact ⟨C,fun w H ok => h w H (le w H ok)⟩

end Script
end GMP.Near.Vista

/-! # Eight current tour ranks for the old and new coordinate pairs -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


open GMP.Tour.Quick (State)
open GMP.Queries.Tracks (Pairs)

variable {X : Type}

def position (q : State) (j : ℕ) := (Tour.Quick.rank q j).1

def rank (p : State × ℕ) := position p.1 p.2

def rankCode : Script (fun _ _ => True) 0 rank where
  run w := Tour.Quick.rank w.1 w.2
  checked := Tour.Quick.rank_checked
  value _ := rfl
  time := by
    obtain ⟨C,h⟩ := Tour.Quick.rate
    refine ⟨C+11,?_⟩
    rintro ⟨z,k⟩ H _
    have r := h z.2.1.1 z.2.1.2 ((z.1.1.1[k]?.getD (0,0)).2+1) z.2.2.2
    simp only [Tour.Quick.rank,Cost.bind,Cost.read,Cost.add,Cost.sub,ret]
    omega

def look (p : X → ℕ → Prop) (i : Focus X State) {u : X → ℕ} (v : View Bit u) :
    Script p 0 (fun w => position (i.split w).2 (u w)) :=
  (Script.pick (q := fun _ _ => True) i rankCode .index v).weaken p (fun _ _ _ => trivial)

def ranks (q : State) (a : Pairs) : Radix.Key :=
  (position q a.1.1,position q a.1.2,position q a.2.1,position q a.2.2)

def rankBlock (p : X → ℕ → Prop) (i : Focus X State) {u : X → Pairs} (v : View Bit u) :
    Script p 0 (fun w => ranks (i.split w).2 (u w)) :=
  (look p i (.fst (.fst v))).pair ((look p i (.snd (.fst v))).pair
    ((look p i (.fst (.snd v))).pair (look p i (.snd (.snd v)))))

def vector (n : ℕ) (q : State) (v : Thick.Four) : Short.Columns :=
  (ranks q (Cords.leaves (n,v.1)), ranks q (Cords.leaves (n,v.2)))

def vectors (x : ℕ × Thick.Four) :=
  (Cords.leaves (x.1,x.2.1),Cords.leaves (x.1,x.2.2))

def vectorsCode : Formula Bit vectors := by fixed_formula [Cords.leavesCode]

def vectorCode (p : X → ℕ → Prop) (i : Focus X State) {v : X → ℕ × Thick.Four}
    (r : View Bit v) :
    Script p 0 (fun w => vector (v w).1 (i.split w).2 (v w).2) := by
  let a := (Script.fixed p (Formula.focus r vectorsCode))
  let c := (Focus.first X (Pairs × Pairs)).trans i
  let b (z : X × Pairs × Pairs) := p z.1
  exact a.bind ((rankBlock b c (.fst (.snd .arg))).pair (rankBlock b c (.snd (.snd .arg))))

end GMP.Near.Vista

/-! # The two sparse corrections of one face -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


variable {X : Type}

def scan (F : Thick.Device W Z) (v : ShelfDay W F.D F.Y) (q : Thick.Query) :=
  (F.coordinates.run (v,q)).1.2

def scanCode (t : Thick.Transparent F) :
    Script (fun z H => ∀ q, (F.coordinates.run (z.1,q)).2 ≤ H) 1
      (fun z : ShelfDay W F.D F.Y × Thick.Query => scan F z.1 z.2) where
  run z := ((F.coordinates.run z).1.2,(F.coordinates.run z).2)
  checked := t.checked
  value _ := rfl
  time := by
    refine ⟨0,fun z H h => ?_⟩
    simpa only [Nat.one_mul,Nat.zero_add] using h z.2

def read (F : Thick.Device W Z) (n : ℕ) (v : ShelfDay W F.D F.Y)
    (w : Tour.Quick.State) (q : Thick.Query) := vector n w (scan F v q)

def readCode (i : Inputs E F) (t : Thick.Transparent F) :
    Script (fun z => Budget i z.1) 1
      (fun z : E × Thick.Query => read F (i.source z.1).1 (i.day.split z.1).2
        (i.quick.split z.1).2 z.2) := by
  let a := (Focus.first E Thick.Query).trans i.day
  let b := (Focus.first E Thick.Query).trans i.quick
  let v := (Focus.first (E × Thick.Query) Thick.Four).trans b
  let r := Script.pick (q := fun z H => ∀ q, (F.coordinates.run (z,q)).2 ≤ H)
    a (scanCode t) (u := Prod.snd) (by certify_cost) (.snd .arg)
  let pos : (E × Thick.Query) × Thick.Four → ℕ × Thick.Four :=
    fun z => ((i.source z.1.1).1,z.2)
  have proj : View Bit pos := .pair (.fst (.comp (.fst (.fst .arg)) i.source_ok)) (.snd .arg)
  exact r.bind (vectorCode _ v proj)

def inspect (i : Inputs E F) (e : E) (q : Thick.Query) :=
  read F (i.source e).1 (i.day.split e).2 (i.quick.split e).2 q

def inspectCode (i : Inputs E F) (t : Thick.Transparent F) {a : X → E}
    (v : Focus X E) (eq : ∀ x, (v.split x).2 = a x)
    {q : X → Thick.Query} (code : Formula Bit q) :
    Script (fun x => Budget i (a x)) 1 (fun x => inspect i (a x) (q x)) := by
  have same : (fun x => (v.split x).2) = a := funext eq
  subst a
  let y := (Focus.first X Thick.Query).trans v
  let k := Script.pick (q := Budget i) y (readCode i t)
    (u := Prod.snd) (by certify_cost) (.snd .arg)
  exact (Script.fixed (fun x => Budget i (v.split x).2) code).bind k

end GMP.Near.Vista

/-! # Addresses for a local representative and for both upper faces -/

namespace GMP.Near.Vista

open GMP.Cost GMP.Near.Fixed GMP.Panels GMP.Shell.Meta
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Console (Focus)
open GMP.Panels.Thick (ShelfDay)
open GMP.Plugs (Record)

variable {E W Z : Type} {F : Thick.Device W Z}


abbrev Side := Bool × ℕ × Short.Columns
abbrev Upper := Side × Side

theorem scalarRequest : Scalar Bit Tier.Request := by certify_cost

def crest (R : Record) (j : ℕ) := (Shell.Meta.readAt R.1 j).shell

def head (x : Record × ℕ) := crest x.1 x.2
def headCode : Formula Bit head := by fixed_formula

def exitFace (x : Record × ℕ) : Thick.Query := (true,x.2,Plugs.access (x.1,true,x.2))
def exitCode : Formula Bit exitFace := by fixed_formula [Plugs.accessCode]

def aim (b : Bool) (z : Tier.Request) :=
  if b then (EntryList.send z.2.1).2 else (EntryList.send z.2.1).1

def aimCode (b : Bool) : Formula Bit (aim b) := by
  cases b <;> fixed_formula [EntryList.sendCode]

def polar (b : Bool) (z : Tier.Request) : Thick.Query := (false,(aim b z).2)
def polarCode (b : Bool) : Formula Bit (polar b) := by fixed_formula [aimCode b]

def tag (b : Bool) (z : Record × Tier.Request) :=
  ((aim b z.2).1,crest z.1 (aim b z.2).2.1)

def tagCode (b : Bool) : Formula Bit (tag b) := by fixed_formula [aimCode b]

def line (F : Thick.Device W Z) (n : ℕ) (R : Record) (z : ShelfDay W F.D F.Y)
    (q : Tour.Quick.State) (g : ℕ → Bool) (j : ℕ) : Side :=
  (g j,crest R j,read F n z q (exitFace (R,j)))

namespace Inputs

variable (i : Inputs E F)

def low (w : E × ℕ) : Side :=
  (i.guard w,crest (i.source w.1).2 w.2,inspect i w.1 (exitFace ((i.source w.1).2,w.2)))

def high (b : Bool) (e : E) : Side :=
  ((aim b (i.issue e)).1,crest (i.source e).2 (aim b (i.issue e)).2.1,
    inspect i e (polar b (i.issue e)))

def upper (e : E) : Upper := (i.high false e,i.high true e)

def lowCode (tr : Thick.Transparent F) :
    Script (fun w => Budget i w.1) 1 i.low := by
  let cfg (w : E × ℕ) := ((i.source w.1).2,w.2)
  have view : View Bit cfg := .pair (.snd (.comp (.fst .arg) i.source_ok)) (.snd .arg)
  let call := inspectCode i tr (a := Prod.fst) (Focus.first E ℕ) (fun _ => rfl)
    (Formula.focus view exitCode)
  exact (Script.fixed (fun w => Budget i w.1) i.guardCode).pair
    ((Script.fixed _ (Formula.focus view headCode)).pair call)

def highCode (tr : Thick.Transparent F) (b : Bool) :
    Script (Budget i) 1 (i.high b) := by
  let cfg (e : E) := ((i.source e).2,i.issue e)
  have view : View Bit cfg := .pair (.snd i.source_ok) i.issue_ok
  let tag := Script.fixed (Budget i) (Formula.focus view (tagCode b))
  let call := (Script.fixed (Budget i) (Formula.focus i.issue_ok (polarCode b))).bind
    (readCode i tr)
  exact (tag.pair call).after (g := fun z => (z.2.1.1,z.2.1.2,z.2.2)) (by fixed_formula)

def upperCode (tr : Thick.Transparent F) :
    Script (Budget i) 2 i.upper :=
  (i.highCode tr false).pair (i.highCode tr true)

end Inputs

end GMP.Near.Vista
