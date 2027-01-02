import NR15.WP.Pivot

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

namespace Measure

abbrev Args (F X : Type) := (Cursor F X × Ref F) × ℕ × ℕ
abbrev Test (F X : Type) := Args F X × ℕ × ℕ
abbrev Answer (F : Type) := ((Bool × Bool) × ℕ × ℕ) × (ℕ × ℕ) × F × Ref F

def reverse (x : Answer F) := x.1.1.1
def split (x : Answer F) := x.1.1.2
def row (x : Answer F) := x.1.2.1
def cut (x : Answer F) := x.1.2.2
def left (x : Answer F) := x.2.1.1
def extra (x : Answer F) := x.2.1.2
def coeff (x : Answer F) := x.2.2.1
def child (x : Answer F) := x.2.2.2
def cur (x : Test F X) := x.1.1.1
def second (x : Test F X) := x.1.1.2
def floor (x : Test F X) := x.1.2.1
def top (x : Test F X) := x.1.2.2
def found (x : Test F X) := x.2.2
def full (x : Test F X) := (cur x).1.1.1
def keep (x : Test F X) := max (floor x) (found x)
def initial (x : Test F X) := lowerAt (cur x).2.2.2 (keep x)
def both (x : Test F X) := decide (0 < found x) && decide (found x = top x)
def small (x : Test F X) : Answer F :=
  (((decide (top x < found x),decide (min (top x) (found x) ≠ 0)),
    max (top x) (found x)-1,keep x),(x.2.1,0),0,initial x)
def ask (x : Test F X) (r : Ref F) := ((cur x).2.2.1,r,top x-1)
def scale (v : Sensor F X) (x : Test F X) :=
  readAt (v.value (cur x).2.2.1) (initial x) (top x-1) /
    readAt (v.value (cur x).2.2.1) (second x) (top x-1)
def plan (z : Test F X × F) : Difference F X :=
  (((cur z.1).1.1,(cur z.1).2.2.1),initial z.1,second z.1,z.2)
def report (z : (Test F X × F) × Vector F) : Answer F :=
  let x := z.1.1
  (((false,decide (hi z.2 ≠ 0)),top x-1,keep x),(full x,full x+1),
    z.1.2,Atlas.raw (vec z.2) (top x-1))
def large (v : Sensor F X) (x : Test F X) :=
  let z := (x,scale v x)
  report (z,difference v (plan z))
def select (v : Sensor F X) (x : Test F X) := if both x then large v x else small x

def turn (v : Sensor F X) (x : Args F X) : Test F X := (x,Cursor.main v x.1.1)
def run (v : Sensor F X) (x : Args F X) := select v (turn v x)
def cost (v : Sensor F X) (x : Args F X) :=
  (Cursor.count v x.1.1 + extra (run v x)) * (Cursor.fee v x.1.1+1)

theorem quick_scale (v : Sensor F X) :
    Quick F (fun x : Test F X => v.width (cur x).2.2.1) (scale v) := by
  have a := v.locate.compose (show Fixed F (fun x : Test F X => ask x (initial x)) by circuit)
  have b := v.locate.compose (show Fixed F (fun x : Test F X => ask x (second x)) by circuit)
  exact (a.pair b).thenFixed (show Fixed F (fun x : F × F => x.1 / x.2) by circuit)

theorem quick_large (v : Sensor F X) :
    Quick F (fun x : Test F X => (full x+1)*(v.width (cur x).2.2.1+1))
      (large v) := by
  let d (x : Test F X) := (full x+1)*(v.width (cur x).2.2.1+1)
  have t := ((Quick.fixed (F:=F) d Fixed.var).pair
    ((quick_scale v).enlarge (fun x => Nat.le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))
  have b := t.thenFixed (show Fixed F (plan (F:=F) (X:=X)) by circuit)
  exact (t.pair (b.after (quick_difference v)
    (fun _ => Nat.mul_le_mul_right _ (Nat.le_succ _)))).thenFixed (show Fixed F (report (F:=F) (X:=X)) by circuit)
end Measure

end NR15.WP
