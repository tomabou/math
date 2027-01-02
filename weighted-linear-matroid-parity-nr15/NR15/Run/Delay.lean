import NR15.Run.Holes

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

abbrev Command (S X Y : Type) := Row (S × X) ((S × ℕ) × Y)

def elapse (a : (S × ℕ) × X) := decide (0 < a.1.2)
def pass (need : S → Bool) (f : X → Bool) (a : (S × ℕ) × X) :=
  need a.1.1 && !(f a.2)
def rest (nilY : Y) (a : (S × ℕ) × X) :=
  ((a.1.1,a.1.2-1),false,nilY)
def passthrough (nilY : Y) (a : (S × ℕ) × X) := (a.1,true,nilY)
def finish (need : S → Bool) (a : ((S × ℕ) × X) × ((S × ℕ) × Y)) :=
  (a.2.1,need a.1.1.1,a.2.2)

def delay (cmd : Command S X Y) (need : S → Bool) (f : X → Bool) (nilY : Y) :
    Tick (S × ℕ) X Y := fun a b t =>
  1 ≤ t ∧ if elapse a then rest nilY a = b
    else if pass need f a then passthrough nilY a = b
    else ∃ e, cmd (a.1.1,a.2) e t ∧ finish need (a,e) = b

variable {cmd : Command S X Y}
theorem pay_delay (h : Bill F cmd) (k : Fixed F need) (z : Fixed F f)
    (w : Fixed F (fun _ : S => nilY)) : Bill F (delay cmd need f nilY) := by
  have a : Fixed F (elapse (S:=S) (X:=X)) := by circuit
  have b : Fixed F (pass need f) := by circuit
  have e : Fixed F (rest (X:=X) (S:=S) nilY) := by
    let f := Fixed.var (F:=F) (X:=(S × ℕ) × X)
    exact (f.fst.fst.pair (f.fst.snd.dec (.num 1))).pair
      ((Fixed.bit false).pair (f.fst.fst.seq w))
  have s : Fixed F (passthrough (X:=X) (S:=S) nilY) :=
    Fixed.var.fst.pair ((Fixed.bit true).pair (Fixed.var.fst.fst.seq w))
  have t : Fixed F (finish (X:=X) (Y:=Y) need) := by circuit
  apply Bill.uniform
  intro I x y T l
  have p : Budget T := fun i => (l i).1
  apply Paid.split p (a.paid x p)
  · exact (e.paid _ (p.pull Subtype.val)).congr fun i => by
      simpa only [ite_eq_left i.property] using (l i).2
  let J := {i : I // elapse (x i) ≠ true}
  have p' : Budget (fun i : J => T i) := p.pull Subtype.val
  apply Paid.split p' (b.paid (fun i : J => x i) p')
  · exact (s.paid _ (p'.pull Subtype.val)).congr fun i => by
      simpa only [ite_eq_right i.val.property,ite_eq_left i.property] using (l i.val).2
  let L := {j : J // pass need f (x j) ≠ true}
  have o : Budget (fun i : L => T i.val) := p'.pull Subtype.val
  have m (i : L) : ∃ e, cmd ((x i.val).1.1,(x i.val).2) e (T i.val) ∧
      finish need (x i.val,e) = y i.val := by
    simpa only [ite_eq_right i.val.property,ite_eq_right i.property] using (l i.val).2
  choose u r v using m
  have d := Paid.input (F:=F) (a:=fun i : L => x i.val) (T:=fun i => T i.val)
  exact ((d.pair ((d.fst.fst.pair d.snd).seq (h.paid r))).seq (t.paid _ o)).congr v

end Flow

end NR15.Run
