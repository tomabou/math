import NR53.InitLabPatch
import NR53.LiningMove

/-! The group slope distinguishes growing, shrinking and stationary roots using a constant number of index operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}
open Reserve Reserve.Strand OrderTree
open Phys.Uncut.Timeline.Track
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ} {r : I → X}

def form (a : PriceIndex) (t i len : ℕ) : ℕ × ℕ :=
  if a.1.1 i = i then
    if groupSlope a i = 1 then (0,0)
    else if groupSlope a i = -1 ∧ 0 < len then (t+len,0) else (0,len)
  else (0,0)

theorem form_correct (e : CountsFor w A) (i : Fin n) (l t : ℕ)
    (h : w.guide.stage.level i ≠ 2 → l = (x.2 i.val).1) :
    form A t i.val l = rootEntry w t i := by
  rw [form,e.1.key i,rootEntry]
  by_cases p : w.guide.stage.pin i = i
  · have s := e.slope i
    rw [p] at s
    rw [p,ite_eq_left rfl,ite_eq_left rfl,s,encode]
    split_ifs <;> simp_all
  rw [ite_eq_right p,ite_eq_right (mt Fin.ext p)]

theorem fixed_form {a : X → PriceIndex} {t i l : X → ℕ}
    (z : Fixed F a) (b : Fixed F t) (q : Fixed F i) (m : Fixed F l) :
    Fixed F (fun x => form (a x) (t x) (i x) (l x)) := by
  have s := fixed_groupSlope z q
  have p := Fixed.num (X:=X) (F:=F) 0
  have d := p.pair p
  have u := Fixed.by_test (p.lt m) ((b.inc m).pair p) (p.pair m)
  have y := Fixed.by_test (s.sameInt (.int (-1))) u (p.pair m)
  have w := Fixed.by_test (s.sameInt (.int 1)) d y
  refine (Fixed.by_test ((z.fst.fst.get q).eq q) w d).congr ?_
  intro x
  unfold form
  split_ifs <;> simp_all

/-! Initialize the expiration tree with one pass over all axes. Only root addresses are given nonzero entries. -/
abbrev StartDates (F : Type) := ℕ × Mem (Pile F) × PriceIndex

def emptyDate : Calendar := ((0,fun _ => 0),fun _ => (0,0),PriorityTree.clear)

def firstValue (v : StartDates F) (i : ℕ) : EntryValue :=
  (form v.2.2 0 i (v.2.1 i).1,0)

def beginDates (v : StartDates F) :=
  change v.1 0 emptyDate (serial v.1) (firstValue v)

theorem initial_dates (e : CountsFor w A) :
    InDate w x (beginDates (n,(thin x).2,A)) := by
  let l : StartDates F := (n,(thin x).2,A)
  have q (i : Fin n) : ((beginDates l).2.1 i.val,(beginDates l).1.2 i.val) = firstValue l i.val :=
    (changes n 0 emptyDate (serial n) (firstValue l) i.val).trans
      (ite_eq_left ((serial_occurs ..).mpr i.isLt))
  have a : (beginDates l).1.2 = (fun _ => 0) := by
    funext i
    by_cases h : i < n
    · exact congrArg Prod.snd (q ⟨i,h⟩)
    have y := changes n 0 emptyDate (serial n) (firstValue l) i
    rw [ite_eq_right (mt (serial_occurs ..).mp h)] at y
    exact congrArg Prod.snd y
  change InDate w x (beginDates l)
  refine ⟨by rw [a];exact ColdRows.start w,fun i => ?_,?_⟩
  · exact (congrArg Prod.fst (q i)).trans (form_correct e i _ 0 (fun _ => rfl))
  apply repair_valid (z:=emptyDate) (PriorityTree.fresh n)
  intro i h
  exact (serial_occurs n _).mp ⟨i,h,rfl⟩

theorem fixed_emptyDate (F X : Type) [Field F] [DecidableEq F] :
    Fixed F (fun _ : X => emptyDate) := by
  have u := Fixed.num (F:=F) (X:=X) 0
  exact (u.pair u.empty).pair ((u.pair u).empty.pair PriorityTree.fixed_clear)

theorem fixed_first (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun x : StartDates F × ℕ => firstValue x.1 x.2) := by
  have q := Fixed.var (F:=F) (X:=StartDates F × ℕ)
  exact (fixed_form q.fst.snd.snd (.num 0) q.snd (q.fst.snd.fst.get q.snd).fst).pair (.num 0)

end NR53.Front.Look.ScanEnv.Initial
