import NR53.FlowVelocityBuild
import NR53.SkylarkChange
import NR53.SkylarkFixed
import NR53.FlowPickSparse
import NR53.BranchOrderProgram
import NR53.BranchZoneStep
import NR53.FlowVelocityList

/-! The breakpoint predicate needs just four calls to the scalar speed reader. Cropping either entire rate vector is unnecessary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial.Rates
open Finset Classical Skew Skew.Hubs Wedge
open Phys Phys.Bands Phys.Uncut Phys.Uncut.Timeline Phys.Uncut.Timeline.Track
open Reserve Reserve.Strand OrderTree
variable {F X Y : Type} [Field F] [DecidableEq F]
  {I : Type*} {T : I → ℝ} {r : I → X} {n m i j k t d : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H} {x old : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {A B : PriceIndex} {e : Reserve.Shelf} {s : Finset (Fin n)}
open Alarm.Segments

section
variable {N j₀ : X → ℕ} {f g : X → Mem ℤ}

def proposed (n : ℕ) (f g : Mem ℤ) (i : ℕ) : Bool :=
  decide (i < n) && (decide (i = 0) ||
    (!decide (Alarm.Segments.change f g i = Alarm.Segments.change f g (i-1)) ||
      !(!decide ((Alarm.Segments.change f g i).1 = -1) &&
      !decide ((Alarm.Segments.change f g i).2 = -1))))

theorem proposed_iff (n : ℕ) (f g : Mem ℤ) (i : ℕ) :
    proposed n f g i = true ↔ i ∈ cuts n f g := by
  simp [proposed,cuts,Alarm.Segments.passive]
  tauto

def Reads (F : Type) [Field F] [DecidableEq F] (f : X → Mem ℤ) :=
  Fixed F (fun z : X × ℕ => f z.1 z.2)

theorem Reads.atIndex {p : Y → X} {j : Y → ℕ}
    (h : Reads F f) (q : Fixed F p) (s : Fixed F j) :
    Fixed F (fun z => f (p z) (j z)) :=
  (q.pair s).seq h

theorem fixed_action {p q : X → ℤ} (h : Fixed F p) (e : Fixed F q) :
    Fixed F (fun z => Alarm.Segments.action (p z) (q z)) :=
  (h.sameInt e).by_test ((Fixed.int 0).pair (.int 0)) (h.pair e)

theorem fixed_proposed {p : Y → X} {j : Y → ℕ} (q : Fixed F p) (a : Fixed F j)
    (u : Fixed F N) (h : Reads F f) (k : Reads F g) :
    Fixed F (fun z => proposed (N (p z)) (f (p z)) (g (p z)) (j z)) := by
  have x := fixed_action (h.atIndex q a) (k.atIndex q a)
  have b := a.dec (.num 1)
  have y := fixed_action (h.atIndex q b) (k.atIndex q b)
  have m := (x.fst.sameInt (.int (-1))).neg.both (x.snd.sameInt (.int (-1))).neg
  have l := (a.lt (q.seq u)).both
    ((a.eq (.num 0)).either ((Select.pair_same_fixed x y).neg.either m.neg))
  exact l

end

/-! Build the canonical instruction stream from a sorted boundary list, using the old and new speed readers at the left endpoint of each interval. -/
section
variable {N : X → ℕ} {f g : X → Mem ℤ} {side : X → Bool}

theorem fixed_order {p : Y → X} {i j : Y → ℕ} (b : Fixed F side)
    (a : Reads F f) (h : Reads F g) (q : Fixed F p) (v : Fixed F i) (w : Fixed F j) :
    Fixed F (fun z => Alarm.Segments.order (side (p z)) (f (p z)) (g (p z)) (i z) (j z)) := by
  have x := a.atIndex q v
  have y := h.atIndex q v
  have u := q.seq b
  have r := Alarm.Relay.point_fixed u v x y
  exact (r.fst.fst.pair (u.pair (v.pair ((x.sameInt y).by_test v w)))).pair r.snd

theorem paid_orders (h : Budget T) (q : Fixed F N) (a : Reads F f) (b : Reads F g)
    (u : Fixed F side)
    (w : Paid F r (fun i => addresses (cuts (N (r i)) (f (r i)) (g (r i)))) T)
    (l : ∀ i, ((cuts (N (r i)) (f (r i)) (g (r i))).card:ℝ) ≤ T i) :
    Paid F r (fun i => Select.commands (N (r i)) (side (r i)) (f (r i)) (g (r i))) T := by
  have v := Fixed.var (F:=F) (X:=X × SparseKeys.Series)
  have y := Fixed.var (F:=F) (X:=(X × SparseKeys.Series) × ℕ)
  have c := y.fst.fst
  have n := c.seq q
  have e := y.fst.snd
  have d := fixed_order u a b c (Select.read_fixed n e y.snd)
    (Select.read_fixed n e (y.snd.inc (.num 1)))
  have z := Select.order_fixed (v.fst.seq u) (Fixed.int 0).empty (Fixed.int 0).empty
    (v.fst.seq q) (v.fst.seq q)
  have k := ((Paid.input (a:=r)).pair w).seq (v.snd.fst.payTab z d _ h l)
  exact w.fst.pair (k.congr (fun _ => Select.orders_eq ..))

/-! A dense pass suffices at initialization and on the short row side. An unchanged partition needs only the possible command at position zero. -/
theorem paid_dense (h : Budget T) (q : Fixed F N) (a : Reads F f) (b : Reads F g)
    (u : Fixed F side) (l : ∀ i, (N (r i):ℝ) ≤ T i) :
    Paid F r (fun i => Select.commands (N (r i)) (side (r i)) (f (r i)) (g (r i))) T := by
  refine paid_orders h q a b u ?_ (fun i => (Nat.cast_le.mpr Alarm.Segments.bounded).trans (l i))
  have z := Fixed.var (F:=F) (X:=X × ℕ)
  refine Select.dense q (fixed_proposed z.fst z.snd q a b) ?_ h l
  intro i j
  rw [proposed_iff]
  exact ⟨fun h => ⟨mem_range.mp (mem_filter.mp h).1,h⟩,And.right⟩

theorem paid_idle (h : Budget T) (q : Fixed F N) (a : Reads F f) (u : Fixed F side) :
    Paid F r (fun i => Select.commands (N (r i)) (side (r i)) (f (r i)) (f (r i))) T :=
  paid_orders h q a a u (Select.idle_pay h q _) fun i =>
    (Nat.cast_le.mpr (Alarm.Segments.flat (fun _ _ => rfl))).trans (by simpa using h i)

end

/-! A layout is built once. The row side has an additional fixed entry, and the column side uses inverse ranks from the initial layout. Neither speed reader copies an array. -/
abbrev Layout := (ℕ × ℕ) × BranchOrder.Output
abbrev One := Layout × PriceIndex
abbrev Change := Layout × PriceIndex × PriceIndex × Ids
abbrev Streams := Alarm.Segments.Stream × Alarm.Segments.Stream

def layoutFor (old : Cabinet F) (n d : ℕ) : Layout :=
  ((n,old.1.1.1.1.1.2),BranchOrder.bundle (BranchOrder.chart n old) d)

def rowRate (L : Layout) (a : PriceIndex) (i : ℕ) : ℤ :=
  if i = L.1.2 then -1 else axisSlope a i

def colRate (L : Layout) (a : PriceIndex) (i : ℕ) : ℤ :=
  axisSlope a (L.2.2.2 i)

def firstPair (v : One) : Streams :=
  (Select.commands (v.1.1.2+1) true (fun _ => 0) (rowRate v.1 v.2),
   Select.commands v.1.1.1 false (fun _ => 0) (colRate v.1 v.2))

def steadyPair (v : One) : Streams :=
  (Select.commands (v.1.1.2+1) true (rowRate v.1 v.2) (rowRate v.1 v.2),
   Select.commands v.1.1.1 false (colRate v.1 v.2) (colRate v.1 v.2))

def changedPair (v : Change) : Streams :=
  (Select.commands (v.1.1.2+1) true (rowRate v.1 v.2.1) (rowRate v.1 v.2.2.1),
   Select.commands v.1.1.1 false (colRate v.1 v.2.1) (colRate v.1 v.2.2.1))

theorem row_eq (f : CountsFor w A)
    (m : x.1.1.1.1.1.2 = old.1.1.1.1.1.2) (i : ℕ) (h : i < old.1.1.1.1.1.2+1) :
    rowRate (layoutFor old n d) A i = Look.rowsAt x i := by
  change (if i = old.1.1.1.1.1.2 then -1 else axisSlope A i) =
    (if true = true ∧ i = x.1.1.1.1.1.2 then -1 else rateAt (contact x) i)
  simp only [m,true_and,eq_self]
  split
  · rfl
  next z =>
    have c := w.state.root.data.bound
    let j : Fin n := ⟨i,by omega⟩
    exact (f.velocity j).trans (w.view.speed j).symm

theorem col_eq (f : CountsFor w A) (b : BranchOrder.Short (BranchOrder.chart n old) d)
    (i : ℕ) (h : i < n) :
    colRate (layoutFor old n d) A i = Look.profile old n d x i := by
  let j : Fin n := ⟨_,(BranchOrder.inverse b h).1⟩
  exact (f.velocity j).trans (w.view.speed j).symm

theorem col_rank (f : CountsFor w A) (b : BranchOrder.Short (BranchOrder.chart n old) d)
    (j : Fin n) :
    colRate (layoutFor old n d) A (BranchOrder.ranks (BranchOrder.chart n old) d j.val) =
      w.guide.velocity j := by
  change axisSlope A (BranchOrder.undo _ d _) = _
  rw [BranchOrder.undone b j.isLt]
  exact f.velocity j

end NR53.Front.Look.ScanEnv.Initial.Rates
