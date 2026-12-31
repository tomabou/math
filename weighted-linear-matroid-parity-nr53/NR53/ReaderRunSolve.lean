import NR53.WindowReader
import NR53.DelayTolls
import NR53.ViewCopy
import NR53.BookRunFront

/-! The solver can be chosen to depend only on its packed command. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Window
open Finset Front Phys Postorder.Split Packing Recovery.Extract Ordinary Substitute.Pool
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {x : Reading F}
  {k : ℕ} {δ : ℝ} {d : Reader F} {T : I → ℝ}

def Keyed (d : Reader F) := ∀ x y, Reading.plan x = Reading.plan y → d x = d y

def PlanCost (k : ℕ) (δ : ℝ) (d : Reader F) :=
  Paid F (fun x : {a : Reading F // licensed a} => x.val.plan)
    (fun x => d x.val) (fun x => Reading.bill k δ x.val)

set_option maxHeartbeats 1200000 in
theorem keyed_solver (F : Type) [Field F] [DecidableEq F] (u : 0 < k) (e : 0 < δ) :
    ∃ d : Reader F, Solver k δ d ∧ Keyed d ∧ PlanCost k δ d := by
  obtain ⟨p,J,K,L,M,hp⟩ := Packing.weighted.{1} F u e
  let d : Reader F := fun x => (p.run x.plan).1
  have w (x : Reading F) {h : ℕ} {E : Mat F x.rows x.pairs} {a : Fin x.pairs → ℤ}
      {P : NR53.Prices x.rows h} (v : x.Fits E a P) :
      Report k x.plan E a P (d x) ∧ ((p.run x.plan).2:ℝ) ≤
        ((0+J+K+L+M:ℕ):ℝ) * Reading.bill k δ x := by
    obtain ⟨y,z,m,_,n,s⟩ := v
    obtain ⟨t,⟨r,o,b⟩,_⟩ := hp x.plan (13*x.size) z y s
    have hv : p.run x.plan = t := r
    unfold d
    rw [hv]
    refine ⟨o,le_trans ?_ (Reading.price (x:=x) 0 J K L M)⟩
    unfold Reading.expense
    rw [Nat.cast_zero,zero_mul,zero_add]
    exact b.trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Reading.target_bound (δ:=δ) m n) (Nat.cast_nonneg L))) le_rfl))
  have r : PlanCost k δ d := by
    refine ⟨p,0+J+K+L+M,fun i => ⟨rfl,?_⟩⟩
    obtain ⟨_,_,_,_,v⟩ := i.property
    exact (w _ v).2
  have t := (Reading.pay_plan (fun x : {a : Reading F // licensed a} => x.val)).mono
    (fun i => Reading.bill_ge (δ:=δ) (k:=k) (x:=i.val))
  refine ⟨d,⟨fun x _ _ _ _ v => (w x v).1,t.seq r⟩,fun x y g => ?_,r⟩
  unfold d
  rw [g]

/-! Copy the selected pair and row masks. Positions outside the two finite domains do not affect certification. -/
def masks (F : Type) : Scope.Seal F Answer := .pair (.vec (.bit false)) (.vec (.bit false))
def span (x : Reading F) := x.rows + x.pairs
def clipped (d : Reader F) (x : Reading F) : Recovery.Extract.Readout F :=
  ((d x).1,(masks F).copy (span x) (d x).2)

theorem clipped_twice (d : Reader F) (x : Reading F) :
    (masks F).copy (span x) (clipped d x).2 = (clipped d x).2 := by
  simp only [clipped,masks,Scope.Seal.copy]
  apply Prod.ext <;> funext j <;> by_cases h : j < span x <;> simp [h]

theorem clipped_key (h : Keyed d) : Keyed (clipped d) := by
  intro x y e
  have g : span x = span y := congrArg (fun w : Command F => w.2.2.1.1 + w.2.1.1.2) e
  unfold clipped
  rw [h _ _ e,g]

theorem keep_choice {p n : ℕ} {a b : Mem Bool} (h : p ≤ n)
    (e : ∀ i < n, b i = a i) : chosen p b = chosen p a := by
  ext i
  simp [chosen,e i.val (i.isLt.trans_le h)]

theorem clipped_valid (h : Solver k δ d) {u : ℕ} {A : Mat F x.rows x.pairs}
    {w : Fin x.pairs → ℤ} {P : Prices x.rows u} (v : x.Fits A w P) :
    Report k x.plan A w P (clipped d x) := by
  have a : chosen x.pairs (clipped d x).2.1 = chosen x.pairs (d x).2.1 :=
    keep_choice (n:=span x) (Nat.le_add_left _ _) (fun i t => ite_eq_left t)
  have b : chosen x.rows (clipped d x).2.2 = chosen x.rows (d x).2.2 :=
    keep_choice (n:=span x) (Nat.le_add_right _ _) (fun i t => ite_eq_left t)
  change chosen (x.plan.2.1.1.2) (clipped d x).2.1 = _ at a
  change chosen (x.plan.2.2.1.1) (clipped d x).2.2 = _ at b
  unfold Report
  dsimp only
  rw [a,b]
  exact h.valid x v

theorem span_bound (x : Reading F) : (span x:ℝ)+1 ≤ Reading.bill k δ x := by
  have z : 0 ≤ x.time := zero_le_one.trans x.budget
  unfold Reading.bill span
  rw [Nat.cast_add]
  apply le_add_of_nonneg_of_le z
  apply le_add_of_nonneg_of_le
  · unfold startTime; positivity
  apply le_add_of_nonneg_left
  unfold Recovery.Extract.charge NR53.Interval.rate Ordinary.Route.multiplier Recovery.target WideChoice.tariff WideChoice.price wideTime
  positivity

/-! A certified solver using only the packed command, with an answer safe to copy out of a local table. -/
structure Prepared (k : ℕ) (δ : ℝ) (d : Reader F) : Prop extends Solver k δ d where
  planCost : PlanCost k δ d
  keyed : Keyed d
  finite : ∀ x, (masks F).copy (span x) (d x).2 = (d x).2

theorem prepared (F : Type) [Field F] [DecidableEq F] (u : 0 < k) (e : 0 < δ) :
    ∃ d : Reader F, Prepared k δ d := by
  obtain ⟨d,z,h,w⟩ := keyed_solver F u e
  let a := fun i : {x : Reading F // licensed x} => i.val
  let C := fun i => Reading.bill k δ (a i)
  have b : Budget C := fun i => Reading.bill_one
  have v := (Reading.pay_plan a).mono (U:=C) (fun _ => Reading.bill_ge)
  suffices c : PlanCost k δ (clipped d) from
    ⟨clipped d,⟨⟨fun x _ _ _ _ l => clipped_valid z l,v.seq c⟩,c,clipped_key h,clipped_twice d⟩⟩
  let plan := fun i => (a i).plan
  have t := Fixed.var (F:=F) (X:=Command F)
  have n : Paid F plan (fun i => span (a i)) C :=
    (t.snd.snd.fst.fst.inc t.snd.fst.fst.snd).paid plan b
  let s := masks F
  unfold PlanCost at w ⊢
  refine w.fst.pair ((w.snd.pair n).seq
    (s.computed.paid _ s.factor (fun i => ?_)))
  apply (Nat.cast_le.mpr (s.linear (span (a i)))).trans
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (span_bound _) (Nat.cast_nonneg _)

/-! The only required data from the slot stack are the current head pointers and the book. -/
def plain (x : Reading F) := (x.1.1,x.2)
def current (x : Reading F) := linksAt x.size x.book
def reduced (x : Reading F) := ((plain x,current x),x.1.2.2.2)

theorem pay_reduced (v : I → Reading F) :
    Paid F (fun i => reduced (v i)) (fun i => (v i).plan) (fun i => (v i).time) := by
  let z := fun i => reduced (v i)
  have a := Paid.input (F:=F) (a:=z) (T:=fun i => (v i).time)
  have b : Budget (fun i => (v i).time) := fun _ => Reading.budget _
  have p := a.fst.fst
  have y := (p.fst.pair ((Fixed.num 0).paid z b)).thenFixed fixed_start b
  have m := y.fst.fst
  have lit := m.seq (lit_cost _)
  have x := Fixed.var (F:=F) (X:=Drive F)
  have t := m.thenFixed (((Fixed.num 2).times x.fst.fst.fst.snd).inc (.num 1)) b
  exact lit.pair (((t.pair p.snd.fst.snd).pair
    (m.fst.snd.pair (a.fst.snd.pair a.snd))).pair
    ((p.snd.fst.fst.pair (p.snd.snd.fst.pair p.fst.fst.snd)).pair p.snd.snd.snd))

theorem Prepared.eval (z : Prepared k δ d) (v : I → Reading F)
    (e : ∀ i, licensed (v i)) :
    Paid F (fun i => reduced (v i)) (fun i => (d (v i)).2) (fun i => Reading.bill k δ (v i)) := by
  have t := z.planCost
  unfold PlanCost at t
  exact ((pay_reduced v).mono (fun _ => Reading.bill_ge)).seq
    ((t.pull (fun i => ⟨v i,e i⟩)).snd)

/-! Identify the current live slot by its depth in the reconstructed tower. -/
section
open Restitch

section

structure Access (x : Reading F) (z : Slim.Start F) : Prop where
  fits : Slim.Fits z
  size : x.size = z.1.1.1.1.width
  towers : x.1.1.2 = z.1.1.1.1.towers
  stack : x.1.2 = Restitch.rebuild z.1.1.1.1 z.2.1 z.2.2

variable {z : Slim.Start F}

theorem Access.level (h : Access x z) {i : ℕ} (e : i < z.1.1.1.1.width) :
    (x.cabinet.2 i).2.1 = Refill.Fast.depth z.1.1.1.1 i z.1.1.1.1.count := by
  change (x.1.1.2 i).2.1 = _
  rw [h.towers,Refill.File.towers,tab_in _ _ e,Refill.File.line,tab_in _ _ e]
  rfl

theorem Access.entry (h : Access x z) {i : ℕ} (e : i < z.1.1.1.1.width) :
    x.book.2.1 i = Slim.slotAt (Slim.build z,z.1.1.1.1.count,i) := by
  have r : i < x.cabinet.1.1.1.1.1.1 := e.trans_eq h.size.symm
  rw [Reading.book,IndexStack.active]
  dsimp only
  rw [tab_in _ _ r,h.stack,h.level e,h.fits.correct le_rfl e,Slim.act_eq _ _ _ e]
  rfl

theorem Access.fronts (h : Access x z) :
    current x = Slim.fronts (Slim.build z) := by
  change linksAt x.size x.book = tab _ z.1.1.1.1.width _
  rw [linksAt,h.size]
  funext i
  by_cases v : i < z.1.1.1.1.width
  · rw [tab_in _ _ v,tab_in _ _ v,h.entry v]
    rfl
  rw [tab_out _ _ (le_of_not_gt v),tab_out _ _ (le_of_not_gt v)]

end

/-! Compute the answer of a prepared reader from the sparse directory. Both the ordinary routine and its accesses are paid. -/
set_option maxHeartbeats 1200000 in
theorem Prepared.from_slots (r : Prepared k δ d) (v : I → Reading F) (z : I → Slim.Start F)
    (j : ∀ i, Access (v i) (z i)) (u : ∀ i, licensed (v i))
    (e : ∀ i, Slim.bookCost (z i).1 ≤ T i) (g : ∀ i, Reading.bill k δ (v i) ≤ T i)
    (Q : I → ℕ) : Paced F (fun i => (plain (v i),z i)) (fun i => (d (v i)).2)
      (fun i => T i*(1+Slim.tariff (z i).1)) Q := by
  let a := fun i => (plain (v i),z i)
  let w := fun i => ((a i,Slim.indexed (z i)),
    (Restitch.rebuild (z i).1.1.1.1 (z i).2.1 (z i).2.2).2.2)
  have h := Paid.input (F:=F) (a:=w) (T:=T)
  have l := (h.fst.snd.fst.seq ((Slim.pay_fronts (fun i => Slim.build (z i))).mono e))
  have t : Paid F w (fun i => reduced (v i)) T := by
    refine ((h.fst.fst.fst.pair l).pair h.snd).congr (fun i => ?_)
    unfold reduced
    rw [(j i).fronts,(j i).stack]
  have b : Budget T := fun i => Reading.bill_one.trans (g i)
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  have x := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have n : Paid F a (fun i => span (v i)) T :=
    y.fst.snd.fst.thenFixed (x.fst.inc x.snd) b
  exact (Slim.with_book (masks F) a z (fun i => (j i).fits) e
    (fun i => (span_bound _).trans (g i)) y.snd n (t.seq ((r.eval v u).mono g)) Q).congr
    (fun i => r.finite _)

end

end NR53.Branched.Window
