import NR53.BookRunFront
import NR53.RestitchKeep

/-! Only the head of the last saved slot on each axis is needed between reads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
open Restitch Restitch.Slim
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip M : Mem ℕ} {ι : Type*} {T : ι → ℝ}
  {z : Slim.Start F}
namespace Bound

abbrev Table := ℕ × Mem (Mem Slot)

def pause (q : Cache F) (i j : ℕ) :=
  if j < Fast.height q i q.1.1.1.count then birth q i j else q.1.1.1.count

def fetch (a : Library F) (i j : ℕ) :=
  (slotAt (a,pause a.1.fast i j,i)).head

def marks (a : Library F) (M : Mem ℕ) : Mem (Mem Slot) :=
  tab (fun _ => vacantSlot) a.1.file.width fun i =>
    store (fun _ => vacantSlot) (M i) (Slot.single (fetch a i (M i)))

def cold (z : Slim.Start F) (M : Mem ℕ) : Table :=
  (Restitch.Slim.limit z.1.1.1.1 z.1.1.1.1.count,marks (build z) M)

def thaw (z : Slim.Start F) (M : Mem ℕ) : IndexStack F :=
  ((cold z M).1,(cold z M).2,(rebuild z.1.1.1.1 z.2.1 z.2.2).2.2)

theorem cold_size (z : Slim.Start F) (M : Mem ℕ) :
    (cold z M).1 = (rebuild z.1.1.1.1 z.2.1 z.2.2).1 :=
  (addr_eq ..).symm

theorem pause_ok (g : Good x v) (e : i < x.width) (h : j ≤ Fast.depth x i x.count) :
    pause (cache x v) i j ≤ x.count ∧
    Fast.depth x i (pause (cache x v) i j) = j := by
  change (if j < Fast.height (cache x v) i x.count then birth (cache x v) i j
    else x.count) ≤ x.count ∧ _
  unfold pause
  change (if j < Fast.height (cache x v) i x.count then birth (cache x v) i j
    else x.count) ≤ x.count ∧ Fast.depth x i
      (if j < Fast.height (cache x v) i x.count then birth (cache x v) i j
       else x.count) = j
  rw [g.height_eq e le_rfl]
  split
  next m => exact ⟨(g.born e m).1.le,(g.born e m).2.2⟩
  next m => exact ⟨le_rfl,le_antisymm (le_of_not_gt m) h⟩

theorem dormant (p : ℕ) (tip : Mem ℕ) (e : i < x.width) (h : o ≤ t)
    (w : j ≤ Fast.depth x i o) :
    (Restitch.run x p tip t).2.2.1 i j = (Restitch.run x p tip o).2.2.1 i j := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    have u : (Restitch.run x p tip (t+1)).2.2.1 i =
        store ((Restitch.run x p tip t).2.2.1 i) (Fast.depth x i t+1)
          ((event x p tip t).bind.slots i) :=
      Restitch.written (x:=x) rfl p tip t ⟨i,e⟩
    rw [u,store_other _ _ (Nat.ne_of_lt (Nat.lt_succ_of_le
      (w.trans (depth_mono x i h)))),ih]

theorem cold_head (g : Slim.Fits z) (e : i < z.1.1.1.1.width)
    (h : M i ≤ Fast.depth z.1.1.1.1 i z.1.1.1.1.count) :
    ((cold z M).2 i (M i)).head =
      ((rebuild z.1.1.1.1 z.2.1 z.2.2).2.1 i (M i)).head := by
  let y := z.1.1.1.1
  have u : pause z.1 i (M i) ≤ y.count ∧ Fast.depth y i (pause z.1 i (M i)) = M i := by
    rw [g.fresh]
    exact pause_ok g.good e h
  rw [cold,marks]
  dsimp only
  rw [tab_in _ _ (show i < (build z).1.file.width from e),store_same]
  change (slotAt (build z,pause z.1 i (M i),i)).head = _
  rw [g.correct u.1 e,act_eq _ _ _ e,rebuild,dormant _ _ e u.1 u.2.ge,u.2]

/-! One predecessor query finds the last page before the next push. -/
theorem pay_pause (a : ι → Fast.Ask F) :
    Paid F a (fun i => pause (a i).1.1 (a i).1.2 (a i).2)
      (fun i => Fast.price (a i).1.1) := by
  have b : Budget (fun i => Fast.price (a i).1.1) := fun _ => Fast.price_pos _
  have y := Fixed.var (F:=F) (X:=Fast.Ask F)
  have t := (fix_records y.fst.fst.fst.fst.fst).paid a b
  have v := (Paid.input.fst.pair t).seq (Fast.paid_prefix _).snd.fst.fst
  have u := Fixed.var (F:=F) (X:=(ℕ × ℕ) × ℕ × ℕ)
  exact ((Paid.input.snd.pair v).pair ((Fast.paid_birth a).pair t)).thenFixed
    ((u.fst.fst.lt u.fst.snd).by_test u.snd.fst u.snd.snd) b

abbrev Pick (F : Type) := (Library F × ℕ) × ℕ

theorem pay_fetch (a : ι → Pick F) :
    Paid F a (fun i => fetch (a i).1.1 (a i).1.2 (a i).2)
      (fun i => Fast.price (a i).1.1.1.fast) := by
  have u := Paid.input (F:=F) (a:=a) (T:=fun i => Fast.price (a i).1.1.1.fast)
  have t := ((u.fst.fst.fst.fst.fst.pair u.fst.snd).pair u.snd).seq (pay_pause _)
  exact (u.fst.fst.pair (t.pair u.fst.snd)).seq (Slim.pay_header _).fst.snd

/-! Total cost of recovering the active saved heads on all axes. -/
theorem pay_marks (a : ι → Library F × Mem ℕ) :
    Paid F a (fun i => marks (a i).1 (a i).2) (fun i => bookCost (a i).1.1.fast) := by
  let n := fun i => (a i).1.1.file.width
  have b : Budget (fun i => bookCost (a i).1.1.fast) := fun i =>
    (Slim.space _).2.2.2.trans (book_room _)
  have v : Budget (fun i => Fast.price (a i).1.1.fast) := fun _ => Fast.price_pos _
  have y := Fixed.var (F:=F) (X:=Library F × Mem ℕ)
  have w := Fixed.var (F:=F) (X:=(Library F × Mem ℕ) × ℕ)
  refine Paid.tabulate (n:=n) (base:=fun _ _ => vacantSlot)
    (f:=fun i j => store (fun _ => vacantSlot) ((a i).2 j)
      (Slot.single (fetch (a i).1 j ((a i).2 j))))
    b v 1 (fun _ => by rw [Nat.cast_one,one_mul];exact front_fee _)
    ((fix_size y.fst.fst.fst.fst.fst.fst.fst).paid a b)
    ((Bind.fix_single Bind.fix_ptr).empty.paid a b) ?_
  let z := fun j : Tick n => (a j.1,j.2.val)
  have k := w.fst.snd.get w.snd
  have g := ((w.fst.fst.pair w.snd).pair k).paid z (v.pull (fun i : Tick n => i.1))
  have r := Fixed.var (F:=F) (X:=ℕ × Pointer)
  exact ((k.paid z (v.pull (fun i : Tick n => i.1))).pair (g.seq (pay_fetch _))).thenFixed
    ((Bind.fix_single Bind.fix_ptr).empty.put r.fst (Bind.fix_single r.snd))
    (v.pull (fun i : Tick n => i.1))

theorem pay_cold (a : ι → Slim.Start F × Mem ℕ) (w : ∀ i, Slim.Fits (a i).1) :
    Paid F a (fun i => cold (a i).1 (a i).2) (fun i => bookCost (a i).1.1) := by
  have b : Budget (fun i => bookCost (a i).1.1) := fun i =>
    (Slim.space _).2.2.2.trans (book_room _)
  have y := Fixed.var (F:=F) (X:=Slim.Start F × Mem ℕ)
  have k := y.fst.fst.fst.fst.fst
  have p := (Fixed.num 1).inc ((fix_records k).times ((Fixed.num 2).times (fix_size k)))
  have v := Paid.input (F:=F) (a:=a) (T:=fun i => bookCost (a i).1.1)
  have g := v.fst.seq ((Slim.pay_build _ (fun i => (w i).count)).mono (fun _ => book_room _))
  exact (p.paid a b).pair ((g.pair v.snd).seq (Bound.pay_marks _))

end Bound

end NR53.Branched.Rescan.Period
