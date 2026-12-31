import NR53.PostCost
import NR53.MeetSpread

/-! Construct a rectangular contact instance in caller-specified address order. Row bits and the leaf grid occupy the two final fields of the postorder job. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap
open Finset Nested Postorder PartialMove Elim

section
variable {F : Type} [Field F] [DecidableEq F]

abbrev Site := ℕ × Mem ℕ × Mem ℕ
abbrev Work (F : Type) := Postorder.Job F × Site

namespace Work
variable (x : Work F)
abbrev count := x.1.count
abbrev width := x.1.width
abbrev flags := x.1.flags
abbrev side := x.1.changed
abbrev d := x.2.1
abbrev pos := x.2.2.1
abbrev label := x.2.2.2

def size := x.d+x.count+1
def span := x.width+x.size
def root := logFactor (2*x.span)
def grades := store x.1.shape.levels x.count x.root

def visible (o i : ℕ) :=
  if o < x.count then (x.flags o).2.2.2.2 (x.label i) else true

def view := NR53.rectangle x.size x.span (fun i j =>
  if j < x.d then 0 else x.1.rows (x.label i) (x.label j))

def marks : Mask := tab (fun _ => false) x.size
  (fun o => tab false x.span (x.visible o))

def pin (o : ℕ) := (x.flags o).1
def coeff (o i : ℕ) :=
  (if x.label i = x.pin o then 1 else 0) - x.1.1.2.2 o (x.label i)
def factors (o : ℕ) := tab 0 x.span (x.coeff o)
def item (o : ℕ) : PartialMove.Op F :=
  if x.side (x.pin o) then byRow (x.pos (x.pin o)) (x.factors o) (fun _ => 1)
  else byCol (x.pos (x.pin o)) (fun _ => 1) (x.factors o)
def idle (F : Type) [Field F] : PartialMove.Op F := outer (fun _ => 0) (fun _ => 0)
def tasks := tab (idle F) x.count x.item

def input : Batch.Input F := ((x.size,x.span),x.view,x.tasks,x.grades,x.marks,x.marks)
def result := Grove.distribute x.input
def atStep := execute x.view x.tasks

theorem pos_size : 0 < x.size := Nat.zero_lt_succ _
theorem long : x.size ≤ x.span := Nat.le_add_left _ _
theorem before : x.count < x.size := Nat.lt_succ_of_le (Nat.le_add_left _ _)
theorem rows : x.d ≤ x.size := (Nat.le_add_right _ _).trans (Nat.le_succ _)
theorem wide : x.width ≤ x.span := Nat.le_add_right _ _

end Work

end

/-! Bound every setup scan by the rectangular input area. -/
section
variable {F : Type} [Field F] [DecidableEq F] {x : Work F}
  {o a b i j k : ℕ} {D : Grid F}
variable {ι : Type*} {w : ι → Work F} {s : ℝ} {T : ι → ℝ}

def area (x : Work F) : ℝ := (x.size:ℝ)*x.span

theorem bounds (x : Work F) : 1 ≤ (x.size:ℝ) ∧ 1 ≤ (x.span:ℝ) ∧
    (x.size:ℝ) ≤ area x ∧ (x.span:ℝ) ≤ area x := by
  have a : (1:ℝ) ≤ x.size := Nat.one_le_cast.mpr x.pos_size
  have b := a.trans (Nat.cast_le.mpr x.long)
  exact ⟨a,b,le_mul_of_one_le_right (by positivity) b,le_mul_of_one_le_left (by positivity) a⟩

theorem budget (w : ι → Work F) : Budget (area ∘ w) :=
  fun _ => (bounds _).1.trans (bounds _).2.2.1

theorem overhead_le (x : Work F) : x.1.overhead ≤ area x := by
  change (↑x.count+1:ℝ)*(↑x.width+↑x.count+1) ≤ (x.size:ℝ)*x.span
  simp only [Work.span,Work.size,Nat.cast_add,Nat.cast_one]
  gcongr ?_ * ?_ <;> linarith

theorem fixed_count : Fixed F (fun x : Work F => x.count) :=
  (Fixed.var (X:=Work F)).fst.fst.fst

theorem fixed_size : Fixed F (fun x : Work F => x.size) :=
  (((Fixed.var (X:=Work F)).snd.fst).inc fixed_count).inc (.num 1)

theorem fixed_span : Fixed F (fun x : Work F => x.span) :=
  (Fixed.var (X:=Work F)).fst.fst.snd.fst.fst.inc fixed_size

theorem pay_view (w : ι → Work F) : Paid F w (fun i => (w i).view) (area ∘ w) := by
  have x := Fixed.var (F:=F) (X:=(Work F × ℕ) × ℕ)
  have y := x.fst.fst
  have m := y.snd.snd.snd
  have h := (y.fst.snd.snd.snd.get (m.get x.fst.snd)).get (m.get x.snd)
  exact fixed_size.payRect fixed_span ((x.snd.lt y.snd.fst).by_test (.lit 0) h) w
    (budget w) (fun i => ⟨(bounds _).2.2.1,(bounds _).2.2.2,le_rfl⟩)

/-! The masks and normalized factors are computed by scalar reads at the caller's physical addresses. -/
theorem pay_marks (w : ι → Work F) :
    Paid F w (fun i => (w i).marks) (area ∘ w) := by
  let U := fun i => ((w i).span:ℝ)
  have b : Budget U := fun _ => (bounds _).2.1
  have a := budget w
  have x := Fixed.var (F:=F) (X:=(Work F × ℕ) × ℕ)
  have y := x.fst.fst
  have f := y.fst.fst.snd.fst.snd.get x.fst.snd
  have g := f.snd.snd.snd.snd.get (y.snd.snd.snd.get x.snd)
  have h := (x.fst.snd.lt y.fst.fst.fst).by_test g (.bit true)
  refine Paid.tabulate (n:=fun i => (w i).size)
    (f:=fun i o => tab false (w i).span ((w i).visible o)) a b 1
    (fun _ => by rw [Nat.cast_one,one_mul];exact le_rfl)
    (fixed_size.paid w a) ((Fixed.bit false).empty.paid w a) ?_
  have z := Fixed.var (F:=F) (X:=Work F × ℕ)
  exact (z.fst.seq fixed_span).payTab (.bit false) h _ (fun j => b j.1) (fun _ => le_rfl)

theorem pay_factors (v : ι → Work F × ℕ) :
    Paid F v (fun i => (v i).1.factors (v i).2) (fun i => ((v i).1.span:ℝ)) := by
  have x := Fixed.var (F:=F) (X:=(Work F × ℕ) × ℕ)
  have y := x.fst.fst
  have f := (y.fst.fst.snd.fst.snd.get x.fst.snd).fst
  have p := y.snd.snd.snd.get x.snd
  have g := (y.fst.fst.snd.snd.get x.fst.snd).get p
  have h := ((p.eq f).by_test (.lit 1) (.lit 0)).sub g
  have z := Fixed.var (F:=F) (X:=Work F × ℕ)
  exact (z.fst.seq fixed_span).payTab (.lit 0) h v (fun _ => (bounds _).2.1)
    (fun _ => le_rfl)

/-! Compile the branch selecting a row or column operation, the pin, and the array of all updates. -/
theorem pay_item (v : ι → Work F × ℕ) :
    Paid F v (fun i => (v i).1.item (v i).2) (fun i => ((v i).1.span:ℝ)) := by
  have x := Fixed.var (F:=F) (X:=(Work F × ℕ) × Mem F)
  have y := x.fst.fst
  have p := (y.fst.fst.snd.fst.snd.get x.fst.snd).fst
  have t := y.fst.snd.snd.fst.get p
  have i := y.snd.snd.fst.get p
  have z := Fixed.num (F:=F) (X:=(Work F × ℕ) × Mem F) 0
  have c := Fixed.lit (F:=F) (X:=(Work F × ℕ) × Mem F) 0
  have a := z.pair (x.snd.pair c.empty)
  have b := i.pair (c.empty.pair (Fixed.lit 1).empty)
  exact (Paid.input.pair (pay_factors v)).thenFixed (t.branch (a.pair b) (b.pair a))
    (fun _ => (bounds _).2.1)

theorem pay_tasks (w : ι → Work F) :
    Paid F w (fun i => (w i).tasks) (area ∘ w) := by
  let U := fun i => ((w i).span:ℝ)
  have b : Budget U := fun _ => (bounds _).2.1
  have a := budget w
  have v := Fixed.lit (F:=F) (X:=Work F) 0
  have g := (Fixed.num (F:=F) (X:=Work F) 0).pair (v.empty.pair v.empty)
  refine Paid.tabulate (n:=fun i => (w i).count) (f:=fun i => (w i).item) a b 1 ?_
    (fixed_count.paid w a) ((g.pair g).paid w a) (pay_item _)
  intro i
  rw [Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (w i).before.le) (by positivity)

/-! Full setup program. Compute all size levels and the root level as integer logarithms, charging their scans. -/
theorem pay_root (w : ι → Work F) : Paid F w (fun i => (w i).root) (area ∘ w) := by
  apply (((Fixed.num 2).times fixed_span).asInt.paid w (budget w)).seq
  have b : Budget (fun i => ((w i).root:ℝ)) := fun _ =>
    Nat.one_le_cast.mpr (logFactor_pos _)
  refine (paid_log F (fun i => 2*(w i).span) b (fun _ => le_rfl)).grow 4 ?_
  intro i
  have v : (w i).root ≤ 2*(w i).span+2 := Nat.log_le_self 2 (2*(w i).span+2)
  have a := Nat.cast_le (α:=ℝ) |>.mpr v
  push_cast at a ⊢
  have t := budget w i
  simp only [Function.comp_apply] at t ⊢
  linarith [(bounds (w i)).2.2.2]

theorem pay_grades (w : ι → Work F) : Paid F w (fun i => (w i).grades) (area ∘ w) := by
  have b := budget w
  have y := ((Postorder.Job.paid_shape (F:=F) (fun i => (w i).1)).seq
    (Grove.paid_levels _)).mono (U:=area ∘ w) (fun _ => overhead_le _)
  have q := (Fixed.var (F:=F) (X:=Work F)).fst.paid w b
  have t := Fixed.var (F:=F) (X:=Mem ℕ × ℕ × ℕ)
  exact ((q.seq y).pair ((fixed_count.paid w b).pair (pay_root w))).thenFixed
    (t.fst.put t.snd.fst t.snd.snd) b

theorem pay_input (w : ι → Work F) : Paid F w (fun i => (w i).input) (area ∘ w) := by
  have m := pay_marks w
  exact ((fixed_size.pair fixed_span).paid w (budget w)).pair ((pay_view w).pair
    ((pay_tasks w).pair ((pay_grades w).pair (m.pair m))))

end

end NR53.Contacts.Remap
