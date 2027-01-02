import NR53.WideLabSessionSteady
import NR53.PageSparseCost
import NR53.CableRead

/-! Locate each original postorder slot inside a mixed time interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open Branched Branched.Restitch Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
  {s : Script} {x y : Grid F}
  {α : Spin.Structure (Fin n)} {π τ χ : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L : Set (Fin n)} {l : ℤ} {i a : Fin n} {v : Fin n → F} {r₀ : Bool}
  {e : Fin m ↪ Fin n} {h₀ : Refill.File F}
local notation "pt" => Postorder.Split.cut
variable {grades : ℕ → ℤ}
open Replace Replace.Adaptive Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {u : Replace.Delayed.Log F}

theorem locate (g : Blocks n f d) (q : k < pt d d.1) :
    posAt d k < d.1 ∧ pt d (posAt d k) ≤ k ∧ k < pt d (posAt d k+1) := by
  induction k with
  | zero =>
    have y : 0 < d.1 := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h,g.zero] at q
      omega
    exact ⟨y,g.zero.le,g.zero.symm.trans_lt (g.step _ y)⟩
  | succ i ih =>
    obtain ⟨b,u,v⟩ := ih (by omega)
    change Pages.advance d i (posAt d i) < _ ∧ pt d (Pages.advance d i (posAt d i)) ≤ _ ∧
      _ < pt d (Pages.advance d i (posAt d i)+1)
    unfold Pages.advance
    simp only [decide_eq_true_eq]
    split
    next e =>
      have h : posAt d i + 1 < d.1 := by
        by_contra t
        have r : posAt d i + 1 = d.1 := by omega
        rw [r] at e;omega
      have z := g.step _ h
      exact ⟨h,e.le,by omega⟩
    exact ⟨b,by omega,by omega⟩

theorem owner (g : Blocks n f d) (v : k < n) :
    let a := assign d n k
    a < d.1 ∧ ∃ j ≤ len d a, k = pt d a + j := by
  rw [has_index d v.le]
  obtain ⟨b,t,z⟩ := locate g (v.trans_eq g.last.symm)
  exact ⟨b,k - pt d (posAt d k),by rw [len];omega,by omega⟩

/-! Use the accumulated duration as an exact time stamp for compressed vector readback. -/
def timing (s : Script) (k : ℕ) : Directive :=
  (0,fun _ => 0,s.clock k,s.duration k,fun _ => false)
def schedule (s : Script) := tab ((0,fun _ => 0,0,0,fun _ => false) : Directive) s.count s.timing
def blank (s : Script) (F : Type) [Field F] : Postorder.Job F :=
  ((s.count,(s.width,s.schedule),fun _ _ => 0),fun _ => 0,fun _ => false,fun _ _ => 0)
def plan (s : Script) (u : Replace.Delayed.Log F) : Draft F :=
  (s.blank F,s.cuts,u,assign s.cuts s.count)
def savedFlag (s : Script) (u : Replace.Delayed.Log F) (k : ℕ) : Directive :=
  (pin (s.plan u) k,fun _ => 0,s.target k,s.duration k,masks s.1 k)
def restore (s : Script) (u : Replace.Delayed.Log F) : Replace.Packet F :=
  (s.count,(s.width,tab (0,fun _ => 0,0,0,fun _ => false) s.count (s.savedFlag u)),
    cells (s.plan u))

theorem schedule_at (b : o < s.count) : (s.blank F).flags o = s.timing o := by
  change s.schedule o = _
  rw [schedule,tab_in _ _ b]

theorem within (v : Correct s.1) (h : k < s.cuts.1) (w : j ≤ len s.cuts k) :
    pt s.cuts k + j < s.count :=
  (Nat.add_le_add_left w _).trans_lt
    ((Agenda.position v.blocks h).trans_lt (v.blocks.room h))

theorem interval (v : Correct s.1) (h : k < s.cuts.1) (w : j ≤ len s.cuts k)
    (n : ℕ) (x : Grid F) :
    let o := pt s.cuts k+j
    twice (((s.blank F).flags o).2.2.1 - ((s.blank F).flags (pt s.cuts k)).2.2.1) =
      (s.session n x).timeAt (pt s.cuts k) j ∧
    twice (((s.blank F).flags o).2.2.1 - ((s.blank F).flags (pt s.cuts k)).2.2.1 +
      ((s.blank F).flags o).2.2.2.1) = (s.session n x).timeAt (pt s.cuts k) (j+1) := by
  have r := within v h w
  have e := (v.blocks.step _ h).trans_le (v.blocks.upper h)
  dsimp only
  rw [schedule_at r,schedule_at e,Session.timeAt,Session.timeAt,Session.elapsed,
    Session.elapsed,sum_range_succ]
  change twice (s.clock (pt s.cuts k+j) - s.clock (pt s.cuts k)) =
    2 * ((s.session n x).elapsed (pt s.cuts k) j) ∧
    twice (s.clock (pt s.cuts k+j) - s.clock (pt s.cuts k) + s.duration _) =
    2 * ((s.session n x).elapsed (pt s.cuts k) j + s.duration _)
  rw [duration_sum _ _ _ r.le,two_mul,two_mul]
  exact ⟨rfl,rfl⟩

/-! A nonzero off-pivot entry is located by one binary search in its own interval. -/
theorem cover (v : Correct s.1) (c : s.Chains n x) :
    Pages.Compressed.Covered (s.plan u) := by
  intro o h i d g
  change o < s.count at h
  let k := assign s.cuts s.count o
  obtain ⟨b,j,m,l⟩ := owner v.blocks h
  change k < s.cuts.1 at b
  change j ≤ len s.cuts k at m
  change o = pt s.cuts k + j at l
  obtain ⟨_,p⟩ := c k b
  have e (a) (w : a ≤ len s.cuts k) := interval v b w n x
  have f := e j m
  dsimp only at f
  rw [← l] at f
  let t := (u.2 i k).1
  have q : Streak.Slot ((s.session n x).timeAt (pt s.cuts k)) t j := by
    unfold Streak.Slot
    rw [← f.1,← f.2]
    change i ≠ (u.1 k).1 at d
    change Delayed.query u k i
      (twice (((s.blank F).flags o).2.2.1 - ((s.blank F).flags (pt s.cuts k)).2.2.1))
      (twice (((s.blank F).flags o).2.2.1 - ((s.blank F).flags (pt s.cuts k)).2.2.1 +
        ((s.blank F).flags o).2.2.2.1)) ≠ 0 at g
    unfold Delayed.query at g
    rw [ite_eq_right d] at g
    exact of_not_not fun f => g (ite_eq_right f)
  refine ⟨b,?_⟩
  change pt s.cuts k + Bisect.boundary (test (s.plan u) k i) s.count = o
  refine (congrArg (pt s.cuts k + ·) (detect (p:=test (s.plan u) k i)
    (by omega : j ≤ s.count) m p.time q ?_ ?_)).trans l.symm
  · intro a w
    dsimp only [Pages.Compressed.test,Script.plan,t]
    rw [ite_eq_left (decide_eq_true w),← (e a w.le).2]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_le]
  intro a w
  exact ite_eq_right (show ¬ decide (a < len (s.plan u).2.1 k) = true from
    fun h => (not_lt_of_ge w) (of_decide_eq_true h))

/-! Unpack exactly the columns, addresses, cell masks and formation prices of the logical saved session. -/
section
variable (v₀ : Correct s.1) (p₀ : Partitioned (s.session n x)
    (s.task y) (pt s.cuts) (len s.cuts))

section

include v₀ p₀

theorem pin_eq (b : o < s.count) :
    pin (s.plan (Delayed.written (s.task y))) o = (s.session n x).address o := by
  let k := assign s.cuts s.count o
  obtain ⟨h,j,m,l⟩ := owner v₀.blocks b
  have q := p₀.pinAt h m
  rw [← l] at q
  exact q

theorem read_eq (b : o < s.count) (i : Fin n) :
    readCell (s.plan (Delayed.written (s.task y))) o i.val =
      Replace.unit F ((s.session n x).address o) i.val - ((s.session n x).result.1.1 o).2 i.val := by
  let k := assign s.cuts s.count o
  obtain ⟨h,j,m,l⟩ := owner v₀.blocks b
  change k < s.cuts.1 at h
  change j ≤ len s.cuts k at m
  change o = pt s.cuts k + j at l
  obtain ⟨a,t⟩ := p₀.chain k h
  have e := (t.signals j m).selected
  have f := p₀.query h m i a e
  have w := interval v₀ h m n x
  rw [← w.1,← w.2,← l] at f
  rw [← l] at e
  change (s.session n x).address o = a.val at e
  rw [e,show Replace.unit F a.val i.val = axis F i a from
    Replace.unit_at F (Equiv.refl _) a i]
  exact f

theorem restore_eq :
    s.restore (Delayed.written (s.task y)) = s.refreshed n x := by
  let u := Delayed.written (s.task y)
  have sz : s.width = n := p₀.width
  have f : (s.restore u).2.1.2 = (s.refreshed n x).2.1.2 := by
    funext o
    by_cases h : o < s.count
    · simp only [restore,refreshed,tab_in _ _ h,savedFlag,u,pin_eq v₀ p₀ h]
    simp only [restore,refreshed,tab_out _ _ (Nat.le_of_not_gt h)]
  refine Prod.ext rfl (Prod.ext (Prod.ext sz f) ?_)
  change cells (s.plan u) = _
  rw [recover (cover v₀ p₀.chain)]
  change rectangle s.count s.width (readCell (s.plan u)) =
    rectangle s.count n (fun k i => Replace.unit F ((s.session n x).address k) i -
      ((s.session n x).result.1.1 k).2 i)
  rw [sz]
  funext o i
  by_cases h : o < s.count
  · by_cases g : i < n
    · rw [rectangle_in _ h g,rectangle_in _ h g]
      exact read_eq v₀ p₀ h ⟨i,g⟩
    simp [rectangle,tab,h,g]
  simp [rectangle,tab,h]

end

/-! A zero-length tape is returned without running elimination on an empty matrix. -/
def dry (s : Script) (F : Type) [Field F] : Replace.Packet F :=
  (0,(s.width,fun _ => (0,fun _ => 0,0,0,fun _ => false)),fun _ _ => 0)

def unpack (s : Script) (y : Grid F) :=
  if decide (s.cuts.1 = 0) then s.dry F else s.restore (Delayed.written (s.task y))

theorem unpack_eq (v : Correct s.1)
    (p : Partitioned (s.session n x) (s.task y) (pt s.cuts) (len s.cuts)) :
    s.unpack y = s.refreshed n x := by
  rw [unpack,restore_eq v p]
  by_cases h : s.cuts.1 = 0
  · have sz : s.width = n := p.width
    have ct : s.count = 0 := by
      have l : pt s.cuts s.cuts.1 = s.count := v.blocks.last
      rw [h,v.blocks.zero] at l
      exact l.symm
    simp [h,dry,refreshed,ct,sz,rectangle]
    constructor <;> funext i <;> rw [tab_out _ _ (Nat.zero_le i)]
  simp [h]

theorem width_pos (p : Partitioned (s.session n x) (s.task y)
    (pt s.cuts) (len s.cuts)) (h : 0 < s.cuts.1) : 0 < s.width := by
  obtain ⟨i,_⟩ := p.chain 0 h
  exact (Nat.zero_le i.val).trans_lt (i.isLt.trans_eq p.width.symm)

def usage (s : Script) :=
  ((s.count:ℝ)+1) + (s.cuts.1:ℝ)*s.width*logFactor s.count

/-! Construct all time stamps and the address-to-block inverse map by elementary scans. -/
theorem paid_assign (a : ι → Sheet) (h : Budget T) (b : ∀ i, ((a i).count:ℝ) ≤ T i) :
    Paid F a (fun i => assign (a i).plan (a i).count) T := by
  let r := Fixed.var (F:=F) (X:=(Sheet × ℕ) × Mem ℕ)
  let k := r.snd.get r.fst.snd
  let next := k.inc (.num 1)
  let l := (r.fst.fst.snd.fst.snd.get next).snd
  let step := r.fst.snd.inc (.num 1)
  let g := r.snd.put step ((l.eq step).branch next k)
  exact Fixed.left.fst.payScan (Fixed.num 0).empty g a h b

theorem paid_schedule (a : ι → Script) (h : Budget T)
    (b : ∀ i, ((a i).count:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).schedule) T := by
  let q := Fixed.var (F:=F) (X:=Script × Mem ℤ)
  let w := Fixed.var (F:=F) (X:=(Script × Mem ℤ) × ℕ)
  let z := ((Fixed.int (F:=F) (X:=Script × Mem ℤ) 0).empty)
  let base := (Fixed.num 0).pair (z.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))
  let c := w.fst.snd.get w.snd
  let d := (w.fst.fst.snd.fst.get w.snd).snd
  let line := (Fixed.num 0).pair ((Fixed.int 0).empty.pair
    (c.pair (d.pair (Fixed.bit false).empty)))
  exact (Paid.input.pair (paid_clock a h b)).seq (q.fst.fst.fst.fst.payTab base line _ h b)

theorem paid_plan (a : ι → Script × Delayed.Log F) (h : Budget T)
    (b : ∀ i, ((a i).1.count:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).1.plan (a i).2) T := by
  have r := Paid.input (F:=F) (a:=a) (T:=T)
  let empty := (Fixed.lit (F:=F) (X:=Script × Delayed.Log F) 0).empty.empty
  let y := (Fixed.int (F:=F) (X:=Script × Delayed.Log F) 0).empty
  have k := r.fst.seq (paid_schedule _ h b)
  have g := r.fst.fst.fst.fst.pair ((r.fst.fst.fst.snd.pair k).pair (empty.paid a h))
  have z := g.pair ((y.pair ((Fixed.bit false).empty.pair empty)).paid a h)
  exact z.pair (r.fst.fst.snd.fst.pair (r.snd.pair (r.fst.fst.seq (paid_assign _ h b))))

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Script
