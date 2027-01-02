import NR53.TieLabLaneRegular
import NR53.TieLabGuardFee
import NR53.TieLabLaneDeparture
import NR53.SimplifyCost

/-! One full tie query resolves the independent branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

section
open Outer.Guard Restitch
variable (y : Trip F) (e : Guard.Kit F δ) (v : I → Trip F)

def Trip.fast := rapid y.focus y.target
def Trip.fastPage := urgent e.d y.focus y.target
def Trip.fastState := revised e.d y.focus y.target
def Trip.fastBoard := y.close (y.fastState e) y.b.1.1
def Trip.fastPrice := Guard.basic δ y.u y.N (y.u^20)
def Trip.fastBill := Guard.bill δ y.u y.N e.E (y.u^20)
def Trip.lag := logFactor y.N

theorem Trip.fastReady : Window.licensed y.fast :=
  ⟨_,_,_,_,rapid_fits y.accepted.toCurrent y.active⟩

theorem Trip.fastOutput (s : State F)
    (g : Current y.focus y.x.1.matrix y.costs y.interim s ∧
      Room y.focus s y.N ∧ Light s y.N ∧ Feed.DepthFit s y.N ∧ Guard.Labels y.focus s) :
    Output y s y.b.1.1 := by
  obtain ⟨q,r,l,f,o⟩ := g
  exact ⟨q.full,q.ordered,q.sums,⟨r.row,r.scale,r.span,r.page,r.main⟩,l,f,o⟩

theorem Trip.fastConclusion (w : y.branch = true) (s : State F) (q : Output y s y.b.1.1)
    (t : MaxTie y.x.1.matrix y.costs y.interim y.sight.chosen y.sight.live
      (chosen y.x.1.pairs s.1.1) (chosen y.x.1.rows s.1.2)) :
    Good y.x y.c y.u y.N (y.close s y.b.1.1) ∧
    Action y.x.1.matrix y.c y.sight (y.exit s y.b.1.1) specialFee ∧
    (y.exit s y.b.1.1).todo < y.sight.todo := by
  have j := y.special_exit w s t
  exact ⟨y.good_exit _ _ q j.1,j.2⟩

theorem Trip.independent (w : y.branch = true) :
    Good y.x y.c y.u y.N (y.fastBoard e) ∧
    Action y.x.1.matrix y.c y.sight (view y.x (y.fastBoard e)) specialFee ∧
    (view y.x (y.fastBoard e)).todo < y.sight.todo := by
  exact y.fastConclusion w (y.fastState e) (y.fastOutput _ 
    (rapid_next y.accepted.toCurrent y.active e.decode y.accepted.room y.labels))
    (rapid_max y.accepted.toCurrent y.active e.decode)

/-! Expose just the sparse slot directory for the full query. -/
theorem fixed_rapid : Fixed F (fun z : Data F => rapid z.1 z.2) := by
  have v := Fixed.var (F:=F) (X:=Data F)
  have m := v.snd.snd
  exact (m.fst.fst.pair m.snd).pair (v.fst.fst.pair (v.snd.fst.pair
    (v.fst.snd.fst.fst.pair (v.fst.snd.fst.snd.pair (.bit true)))))

theorem fixed_rapid_plain (a : I → Settings) (s : I → State F)
    (z : I → Slim.Start F) {T : I → ℝ} (b : Budget T) :
    Paid F (fun i => port (a i) (beginAt (a i) (s i) (z i)))
      (fun i => (Window.plain (rapid (a i) (s i)),z i)) T := by
  have t := (Paid.input (F:=F) (a:=fun i => port (a i) (beginAt (a i) (s i) (z i)))
    (T:=T)).snd
  have g := t.fst.thenFixed (Feed.fixed_bare.seq fixed_rapid) b
  exact (g.fst.fst.pair g.snd).pair t.snd

theorem fast_input :
    Paid F (fun i => (v i).entry) (fun i => (Window.plain (v i).fast,(v i).slot))
      (fun i => (v i).fastBill e) :=
  fixed_rapid_plain (fun i => (v i).focus) (fun i => (v i).target)
    (fun i => (v i).slot) (fun _ => Guard.one)

/-! The special tie reader is charged once, including its slot book. -/
theorem fast_masks :
    Paced F (fun i => (v i).entry) (fun i => (e.d (v i).fast).2)
      (fun i => (v i).fastBill e) (fun i => (v i).lag) := by
  let T := fun i => 499*(v i).fastPrice (δ:=δ)
  have p := e.prepared.from_slots (T:=T) (fun i => (v i).fast)
    (fun i => (v i).slot) (fun i => (v i).shelf.access _ _ _ _)
    (fun i => (v i).fastReady) (fun i => (v i).shelf.book.trans
      (enough_memory (v i).positive e.pos.le (Nat.pow_le_pow_right (v i).positive (by decide))))
    (fun i => rapid_read (v i).accepted.room e.k e.pos (v i).positive)
    (fun i => (v i).lag)
  refine (fast_input e v).into (p.grow 8982 (fun i => ?_))
  norm_num only [Nat.cast_ofNat]
  exact billing le_rfl (mul_nonneg (by norm_num) basic_pos) (v i).shelf.tariff

/-! Issue the special pivot with exactly the masks returned by the decoder. -/
theorem fast_command :
    Paced F (fun i => (v i).entry) (fun i => (v i).fastPage e)
      (fun i => (v i).fastBill e) (fun i => (v i).lag) := by
  have w := (Paced.input (F:=F) (a:=fun i => (v i).entry)
    (T:=fun i => (v i).fastBill e) (Q:=fun i => (v i).lag)).snd.fst
  have b := w.snd.snd
  have z := b.fst
  have n := z.fst.fst.fst.fst.fst
  have a := w.fst.fst
  exact z.pair (((a.snd.pair (a.fst.pair n)).pair
    (b.snd.snd.pair (w.snd.fst.pair (fast_masks e v)))).pair b.snd.fst)

/-! The validated special pivot returns the new surface and address book. -/
theorem fast_print :
    Paced F (fun i => (v i).fastPage e)
      (fun i => (Restart.resume ((v i).fastPage e)).1)
      (fun i => (v i).fastBill e) (fun i => (v i).lag) := by
  have z := fun i => rapid_print (v i).accepted (v i).active e.decode e.pos (v i).room
  have b := fun i => (z i).supported
  have t := Restart.paid_snapshot e.pos (fun i => (v i).fastPage e)
    (fun i => (b i).ready) (fun i => (b i).runs) (fun i => (b i).valid)
  refine (t.fst.cap (fun i => (z i).depth)).grow 41020 (fun i => ?_)
  norm_num only [Nat.cast_ofNat]
  exact (z i).charge.trans (mul_le_mul_of_nonneg_left Guard.at_least (by norm_num))

theorem fast_run :
    Paced F (fun i => (v i).entry) (fun i => Feed.thin ((v i).fastState e))
      (fun i => (v i).fastBill e) (fun i => (v i).lag) :=
  (fast_masks e v).pair ((fast_command e v).seq (fast_print e v))

end

/-! The running envelope pays for a square table in the dual tree. -/
section
variable (y : Trip F) (v : I → Trip F) (p : 0 < δ)

section

include p
theorem trip_square :
    Square (fun i => (v i).u^12) (fun i => (v i).cap δ) := by
  refine ⟨fun i => pow_pos (v i).positive _,fun i => ?_⟩
  have a := (v i).positive
  have b := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (v i).N)
    (one_le_pow₀ (n:=2) (Nat.one_le_cast (α:=ℝ) |>.mpr (logFactor_pos (v i).N)))
  have c := b.trans (Period.Stock.Meter.rate_basic a p.le)
  refine le_trans ?_ Guard.at_least
  unfold Guard.basic
  exact mul_le_mul (Nat.cast_le.mpr (Nat.pow_le_pow_right a (by decide)))
    ((Nat.cast_le.mpr (v i).scope.total).trans c) (by positivity) (by positivity)

end

/-! Fold the new tree exactly once, keeping the marked set and the active basis. -/
section
variable (s : I → State F) (m : I → Mem Bool)

def Trip.post (s : State F) (m : Mem Bool) :=
  (y.x.1.rows,Branched.tree y.job,m,Feed.thin s)

include p
theorem pay_close :
    Paid F (fun i => (v i).post (s i) (m i))
      (fun i => display ((v i).close (s i) (m i))) (fun i => (v i).cap δ) := by
  have t := Paid.input (F:=F) (a:=fun i => (v i).post (s i) (m i)) (T:=fun i => (v i).cap δ)
  have q := trip_square v p
  have j := t.snd.snd.snd
  have w := (t.fst.pair (j.fst.snd.pair t.snd.fst)).seq
    (Forest.paid_simplify (w:=fun i => (s i).1.2) (t:=fun i => Branched.tree (v i).job)
      (m:=fun i => (v i).x.1.rows) q (fun i => by have := (v i).scope.space;omega)
      (fun i => by
        change (v i).x.2.1 < (v i).u^12
        have := (v i).scope.space
        have := (v i).scope.size
        omega))
  exact (t.snd.snd.fst.pair w.snd).pair j

end

/-! Preserve both branch prices when lifting the scan through its closing step. -/
section
variable (e : Guard.Kit F δ) (h : ∀ i, (v i).side)

def Trip.ordinaryTime (e : Guard.Kit F δ) (g : y.side) :=
  y.due δ + e.tariff (y.point g)

theorem Trip.ordinary_left (g : y.side) :
    y.due δ ≤ y.ordinaryTime e g :=
  le_add_of_nonneg_right (zero_le_one.trans (e.tariff_pos _))

theorem Trip.ordinary_right (g : y.side) :
    e.tariff (y.point g) ≤ y.ordinaryTime e g :=
  le_add_of_nonneg_left (zero_le_one.trans (Guard.one.trans (y.due_left δ)))

theorem pay_normal :
    Paced F (fun i => (v i).entry) (fun i => e.answer ((v i).point (h i)))
      (fun i => (v i).ordinaryTime e (h i)) (fun i => (v i).pause) :=
  (e.program (fun i => (v i).point (h i))).mono (fun i => (v i).ordinary_right e _)

end

end

end NR53.Branched.Rescan.Outer
