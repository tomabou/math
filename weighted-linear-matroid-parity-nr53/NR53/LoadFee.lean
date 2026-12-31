import NR53.InitialGridFee
import NR53.Magnitude

/-! A single compiler witness for the initial frame. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Cursor Route
variable {F : Type} [Field F] [DecidableEq F]

variable {I : Type*} {T : I → ℝ}

def room (x : Input F) := 2*x.pairs+x.rows
def levels (x : Input F) := depth x.pairs x.rows (room x)
def prepTime (x : Input F) := (x.rows+1)*(spanSize x+1)*levels x
def runTime (x : Input F) : ℝ := prepTime x

omit [Field F] [DecidableEq F] in
theorem load_bound (x : I → Ordinary.State F) :
    LoadBound (fun i => (x i).1.rows) (fun i => (x i).1.pairs) (fun i => room (x i).1)
      (fun i => runTime (x i).1) := by
  have le (y : Input F) : (y.rows+1)*(spanSize y+1) ≤ prepTime y :=
    Nat.le_mul_of_pos_right _ (logFactor_pos _)
  have r (y : Input F) : y.rows ≤ prepTime y :=
    le_trans (by unfold spanSize;nlinarith) (le y)
  have c (y : Input F) : 2*y.pairs ≤ prepTime y :=
    le_trans (by unfold spanSize;nlinarith) (le y)
  have g (y : Input F) : y.rows*(2*y.pairs) ≤ prepTime y :=
    le_trans (by unfold spanSize;nlinarith) (le y)
  have d (y : Input F) : levels y ≤ prepTime y :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  constructor
  · intro i
    change (1:ℝ) ≤ (prepTime (x i).1:ℝ)
    exact_mod_cast (logFactor_pos _).trans (d (x i).1)
  · intro i; exact Nat.cast_le.mpr (r _)
  · intro i; exact Nat.cast_le.mpr (c _)
  · intro i; unfold runTime; exact_mod_cast g (x i).1
  · intro i; exact Nat.cast_le.mpr (d _)

theorem fixed_emptyForest {X : Type} : Fixed F (fun _ : X => emptyForest) := by
  have w := (Fixed.num (F := F) (X := X) 0).empty
  exact (w.pair (w.pair w)).pair w

theorem fixed_span {X : Type} {b : X → ℕ × ℕ × ℕ} (a : Fixed F b) :
    Fixed F (fun x => span (b x).1 (b x).2.1 (b x).2.2) :=
  (((Fixed.num 2).times a.fst).inc a.snd.fst).inc ((Fixed.num 2).times (a.snd.snd.inc (.num 1)))

theorem paid_load (x : I → Ordinary.State F) :
    Paid F (fun i => Route.entry (x i)) (fun i => loadDesk (x i))
      (fun i => runTime (x i).1) := by
  have q := load_bound x
  let a := fun i => Route.entry (x i)
  let T := fun i => runTime (x i).1
  have h := q.budget
  have input := Paid.input (F := F) (a := a) (T := T)
  have b := input.fst.snd.fst
  have l := input.fst.snd.snd
  have p := input.fst.fst.fst.snd
  have r := input.fst.fst.fst.fst
  have m := ((p.pair r).thenFixed (((Fixed.num 2).times Fixed.left).inc Fixed.right) h)
  have dims := p.pair (r.pair m)
  have n := dims.thenFixed ((fixed_span Fixed.var).asInt) h
  have d := n.seq (paid_log F _ h q.depth)
  have names := (p.pair b).seq (paid_inputTape _ _ h q.pairs)
  have guide := dims.pair (d.pair (b.pair names))
  have roots := (r.pair (p.pair l)).seq (paid_rootTape _ _ _ h q.rows)
  have bound (i : I) :
      ((rootTape (x i).1.rows (x i).1.pairs (x i).2.2).1:ℝ) ≤ T i := by
    rw [root_order (J := (x i).1.decode (x i).2.1) (S := singles (x i)) (N := room (x i).1)
      (fun i => by simp [singles])]
    exact (Nat.cast_le.mpr (root_count _ _ _)).trans (q.rows i)
  have sets := roots.seq (paid_rootShelf _ h bound)
  have lane := (r.pair (p.pair input.snd.fst)).seq (paid_baseLane q _)
  have grid := (r.pair (p.pair (b.pair input.snd))).seq (paid_fullGrid q _ _ _)
  have z := Fixed.num (F := F) (X := Ordinary.State F × Roster × Grid F) 0
  have recs := (z.pair (z.pair (z.pair z))).empty
  have num := ((z.pair recs).paid a h).pair (grid.pair lane)
  have flags := (Fixed.bit (F := F) true).empty.paid a h
  have union := (fixed_emptyForest (F := F)).paid a h
  exact (guide.pair (flags.pair (num.pair (union.pair sets)))).thenFixed (fixed_wrap Fixed.var) h

end NR53.Ordinary.HI
