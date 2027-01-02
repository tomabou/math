import NR15.Retest.Panel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}
variable {R : Probe F X}
variable {o L K J : Mem ℕ} {hit : ℕ → ℕ → Bool} {Y₀ : Type} {y : Y}
  {z : Z} {B : Mem Bool}
variable {b₀ : ℕ → ℕ → Bool}

structure Test (F Y : Type) [Field F] [DecidableEq F] where
  value : Y → ℕ → ℕ → Bool
  width : Y → ℕ
  cell : Quick F (fun x : Y × ℕ × ℕ => width x.1) (fun x => value x.1 x.2.1 x.2.2)

abbrev Card (X Y : Type) := ((ℕ × ℕ × ℕ) × Mem Bool × Mem ℕ) ×
  (X × Y) × ℕ × Mem ℕ × Mem ℕ
def card (n lo hi : ℕ) (B : Mem Bool) (w : Mem ℕ) (x : X) (y : Y)
    (t : ℕ) (p L : Mem ℕ) : Card X Y :=
  (((n,lo,hi),B,w),(x,y),t,p,L)

def check (c : Card X Y) := inRange c.1.1.2.2
def openCard (c : Card X Y) : Line := (c.1.1.2.1,0,c.2.2.2.2)
def work (R : Probe F X) (A : Test F Y) (c : Card X Y) :=
  law c.1.2.2 (R.edge c.2.1.1) (A.value c.2.1.2) c.2.2.1 c.2.2.2.1 c.1.2.1
def time (R : Probe F X) (A : Test F Y) (c : Card X Y) :=
  R.width c.2.1.1 + A.width c.2.1.2
def play (R : Probe F X) (A : Test F Y) := Hike.runs check (work R A) (time R A)
  (fun c => fuel c.1.1.1) openCard

theorem quick_work (R : Probe F X) (A : Test F Y) :
    Quick F (fun c : Card X Y × Line => time R A c.1)
      (fun c => work R A c.1 c.2) := by
  let b := fun c : Card X Y × Line => time R A c.1
  have v := Quick.fixed (F:=F) b Fixed.var
  have a₀ := v.first.second.first
  have j := v.second.first.pair v.second.second.first
  have z := (a₀.first.pair j).after R.cell (fun _ => Nat.le_add_right _ _)
  have m := (a₀.second.pair j).after A.cell (fun _ => Nat.le_add_left _ _)
  let f := fun c : (Card X Y × Line) × ℕ × Bool =>
    let i := c.1.2.1
    let k := c.1.2.2.1
    let L := c.1.2.2.2
    if c.1.1.1.2.1 i && decide (L i = 0) then
      jump c.1.1.1.2.2 c.1.1.2.2.1 c.1.1.2.2.2.1 i k L
        (if c.2.1 = i then c.2.2 else decide (1 < L c.2.1))
    else (i+1,0,L)
  exact (v.pair (z.pair m)).thenFixed (show Fixed F f by unfold f;dsimp only; circuit)

theorem bill_play (R : Probe F X) (A : Test F Y) : Bill F (play R A) :=
  Hike.bill (quick_work R A) (by circuit) (by circuit) (by circuit)

variable {A : Test F Y}
theorem Dig.lift {u v : Line} (z : Dig hi (law w (R.edge x) (A.value y) t p B) u v k) :
    Hike check (work R A) (card n lo hi B w x y t p L) u v k := by
  induction z with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h ih


end NR15.Sponsor
