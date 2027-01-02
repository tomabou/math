import NR15.Pursuit.Back
import NR15.Slope.Packed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pursuit

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}

abbrev Rule := (Mouth.Scale × Mem Bool) × Mem Bool × ℕ
abbrev Job (F : Type) := (Rule × ℕ) × Panel F × (ℕ × Mem Bank.Page) × ℕ

def job (p : Mouth.Scale) (m f : Mem Bool) (t H : ℕ) (y : Panel F)
    (k : ℕ) (book : Mem Bank.Page) (b : ℕ) : Job F := ((((p,m),f,t),H),y,(k,book),b)

def search (v : Rule) (y : Panel F) :=
  Slope.locate (v.1,v.2,y.1)

def data (q : Job F) : Slope.Move F := (q.2.1,q.2.2.2-1,q.1.2)
def more (q : Job F) := decide (0 < q.2.2.2)

def advance (q : Job F) : Job F :=
  let z := Slope.go (data q)
  let u := q.2.2.1
  (q.1,z,(u.1+1,store u.2 u.1 (Slope.head (data q))),search q.1.1 z)

def action : Row (Job F) (Job F) := fun q r t =>
  more q ∧ r = advance q ∧ (Slope.cost (data q):ℝ) ≤ t

theorem pay_search (a : ι → Rule × Panel F) (h : Budget T)
    (e : ∀ i, ((a i).2.1.dims.1:ℝ)+1 ≤ T i) :
    Paid F a (fun i => search (a i).1 (a i).2) T := by
  have g : Fixed F (fun x : Rule × Panel F => (x.1.1,x.1.2,x.2.1)) := by circuit
  exact (g.paid a h).seq (paid_locate.app h (fun i => by
    rw [Nat.cast_add,Nat.cast_one];exact e i))

theorem pay_action : Bill F (action (F:=F)) := by
  apply Bill.uniform
  intro I a b t e
  let d := fun i => data (a i)
  have f (i) : (Slope.wide (d i):ℝ) + 1 + (d i).2.2 + (d i).2.2 * ((arm (d i)).1:ℝ) ≤ t i := by
    simpa only [d,Slope.cost,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using (e i).2.2
  have l (i) := (le_add_of_nonneg_right (a:=(Slope.wide (d i):ℝ)+1+(d i).2.2)
    (by positivity : 0 ≤ ((d i).2.2:ℝ) * (arm (d i)).1)).trans (f i)
  have n (i) := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (l i)
  have r (i) : (Slope.wide (d i):ℝ) ≤ t i := (le_add_of_nonneg_right zero_le_one).trans (n i)
  have h : Budget t := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (n i)
  have y : Paid F a d t := (show Fixed F (data (F:=F)) by unfold data; circuit).paid a h
  have move := y.seq (pay_move d h r
    (fun i => (le_add_of_nonneg_left (by positivity)).trans (l i))
    (fun i => (le_add_of_nonneg_left (by positivity)).trans (f i)))
  have u := y.seq (paid_head d h r)
  have q := Paid.input (F:=F) (T:=t) (a:=a)
  have z := (q.fst.fst.pair move).seq (pay_search _ h n)
  have w : Fixed F (fun v : (ℕ × Mem Bank.Page) × Bank.Page =>
      (v.1.1+1,store v.1.2 v.1.1 v.2)) := by circuit
  exact (q.fst.pair (move.pair (((q.snd.snd.fst.pair u).thenFixed w h).pair z))).congr
    (fun i => (e i).2.1.symm)


end NR15.Pursuit
