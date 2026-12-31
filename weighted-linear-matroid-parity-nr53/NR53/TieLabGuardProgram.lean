import NR53.TieLabGuardKit

/-! Invoice the complete reads at the local price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.Guard
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract Renew Restitch Repair.Actual
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
  {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
  {c : Fin a.1.2 → ℤ} {n N j : ℕ} {issuer : Phys.Uncut.Issuer F}
  {solver : Sparse.Input F → Sparse.Stage F}
  {b f : NR53.Counts} {z : Slim.Start F}
variable (e : Kit F δ) (v : I → Point F) {y₀ : Point F}

structure Asking (y : Point F) : Prop where
  active : y.active = true
  regular : y.needs = false
  nonempty : y.live = true

theorem Asking.opened (g : Asking y₀) (e : Kit F δ) :
    Open (head y₀.a y₀.x) y₀.A (weight y₀.a y₀.c y₀.x) y₀.L (state y₀.x) :=
  y₀.ok.opened e.decode g.regular g.nonempty

theorem Asking.ready (g : Asking y₀) (e : Kit F δ) : Window.licensed y₀.query :=
  ((g.opened e).usable e.decode).1

theorem Asking.tag (g : Asking y₀) (e : Kit F δ) :
    Print δ (e.file y₀) y₀.N (e.localTime y₀) :=
  printed_query y₀.ok.view (g.opened e) e.decode e.pos (e.units_min _ g.active) y₀.size

theorem Asking.rates (g : Asking y₀) (e : Kit F δ) :
    Reading.bill e.k δ y₀.query ≤ 499*e.localTime y₀ ∧
      Slim.bookCost y₀.x.2.2.1 ≤ 499*e.localTime y₀ := by
  have a := e.units_min _ g.active
  exact ⟨read_price y₀.ok.view e.pos a
    (pay_query y₀.ok g.active y₀.range g.regular g.nonempty e.decode),
    y₀.ok.shelf.book.trans (enough_memory y₀.ok.view.positive e.pos.le a)⟩

/-! The first solution mask is produced by the charged directory computation. -/
theorem Kit.bound : Budget (fun i => e.tick (v i)) := fun _ => e.budget _

theorem Kit.masks (g : ∀ i, Asking (v i)) :
    Paced F (fun i => (v i).incoming) (fun i => e.read (v i)) (fun i => e.tick (v i))
      (fun i => (v i).lag) := by
  let T := fun i => 499*e.localTime (v i)
  have p := e.prepared.from_slots (T:=T) (fun i => (v i).query)
    (fun i => (v i).x.2.2) (fun i => (v i).ok.shelf.access _ _ _ _)
    (fun i => (g i).ready e) (fun i => ((g i).rates e).2) (fun i => ((g i).rates e).1)
    (fun i => (v i).lag)
  refine (fixed_plain v (e.bound v)).into (p.grow 8982 (fun i => ?_))
  norm_num only [Nat.cast_ofNat]
  exact billing le_rfl (mul_nonneg (by norm_num) basic_pos) (v i).ok.shelf.tariff

theorem Kit.removes (g : ∀ i, Asking (v i)) :
    Paced F (fun i => (v i).incoming) (fun i => (v i).moved e.d) (fun i => e.tick (v i))
      (fun i => (v i).lag) :=
  pay_moved v (e.bound v) (fun i => e.room _ (g i).active) (e.masks v g)

/-! Pay for the current compressed pivot from a successful query. -/
theorem Kit.printed (g : ∀ i, Asking (v i)) :
    Paced F (fun i => e.file (v i))
      (fun i => ((Restart.resume (e.file (v i))).1,Restart.slotInput (e.file (v i))))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have l := fun i => (g i).tag e
  have b := fun i => (l i).supported
  have p := Restart.paid_snapshot e.pos (fun i => e.file (v i))
    (fun i => (b i).ready) (fun i => (b i).runs) (fun i => (b i).valid)
  refine (p.cap (fun i => (l i).depth)).grow 41020 (fun i => ?_)
  norm_num only [Nat.cast_ofNat]
  exact (l i).charge.trans (mul_le_mul_of_nonneg_left at_least (by norm_num))

theorem Kit.command (g : ∀ i, Asking (v i)) :
    Paced F (fun i => (v i).incoming) (fun i => e.file (v i))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have w := (Paced.input (F:=F) (a:=fun i => (v i).incoming) (T:=fun i => e.tick (v i))
    (Q:=fun i => (v i).lag)).snd.fst
  have y := w.snd.snd
  have z := y.fst
  have n := z.fst.fst.fst.fst.fst
  have a := w.fst.fst
  exact z.pair (((a.snd.pair (a.fst.pair n)).pair
    (y.snd.snd.pair (w.snd.fst.pair (e.masks v g)))).pair y.snd.fst)

/-! The pivot output includes a sparse directory built on the new surface. -/
theorem Kit.swap (g : ∀ i, Asking (v i)) :
    Paced F (fun i => (v i).incoming)
      (fun i => port (v i).a (pivot e.d (v i).a (v i).x))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  let Z := fun i => (v i).incoming
  have p := Paced.input (F:=F) (a:=Z) (T:=fun i => e.tick (v i))
    (Q:=fun i => (v i).lag)
  have q := (e.command v g).seq (e.printed v g)
  have a := (Fixed.bit (F:=F) true).paid Z (e.bound v)
  exact (a.paced _).pair ((p.snd.fst.fst.pair ((e.masks v g).pair q.fst)).pair q.snd)

theorem Kit.halt :
    Paced F (fun i => (v i).incoming)
      (fun i => port (v i).a (idle (v i).x))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have u := Fixed.var (F:=F) (X:=Port F)
  exact (((Fixed.bit false).pair u.snd).paid _ (e.bound v)).paced _

theorem Kit.apply_exchange (g : Asking y₀) (m : y₀.moved e.d = true) :
    e.update y₀ = port y₀.a (pivot e.d y₀.a y₀.x) := by
  have a : y₀.x.1 = true := g.active
  have b : interrupted y₀.a y₀.x = false := g.regular
  have c : awake y₀.a y₀.x = true := g.nonempty
  have f : Guard.removes e.d y₀.a y₀.x = true := m
  unfold Kit.update Point.out Point.next
  rw [step,ite_eq_left a,ite_eq_right (Bool.eq_false_iff.mp b),ite_eq_left c,ite_eq_left f]

/-! The response determines whether the old or the new dictionary will be used. -/
theorem Kit.no_exchange (g : Asking y₀) (m : y₀.moved e.d ≠ true) :
    e.update y₀ = port y₀.a (idle y₀.x) := by
  have a : y₀.x.1 = true := g.active
  have b : interrupted y₀.a y₀.x = false := g.regular
  have c : awake y₀.a y₀.x = true := g.nonempty
  have f : Guard.removes e.d y₀.a y₀.x ≠ true := m
  unfold Kit.update Point.out Point.next
  rw [step,ite_eq_left a,ite_eq_right (Bool.eq_false_iff.mp b),ite_eq_left c,ite_eq_right f]

theorem Kit.search (g : ∀ i, Asking (v i)) :
    Paced F (fun i => (v i).incoming) (fun i => e.update (v i))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  apply Paced.split (e.bound v) (e.removes v g)
  · let j := fun i : {i // (v i).moved e.d = true} => v i.val
    exact (e.swap j (fun i => g i.val)).congr
      (fun i => (e.apply_exchange (g i.val) i.property).symm)
  · let j := fun i : {i // (v i).moved e.d ≠ true} => v i.val
    exact (e.halt j).congr (fun i => (e.no_exchange (g i.val) i.property).symm)

/-! The observed mask is repriced at the cost of a high-band query. -/
section
open Period.Stock

structure Watching (y : Point F) : Prop where
  active : y.active = true
  needs : y.needs = true

theorem Watching.needed (g : Watching y₀) : Renew.needed (Feed.survey F) y₀.data :=
  ⟨⟨y₀.N,y₀.h,y₀.A,y₀.c,y₀.L,y₀.ok.view⟩,g.needs⟩

theorem Watching.price (g : Watching y₀) (e : Kit F δ) :
    Meter.price δ y₀.a.2.1.1 y₀.N 16 e.E ≤ e.tick y₀ := by
  have p : y₀.a.2.1.1^8 < y₀.a.2.1.2 := by
    rcases y₀.range with s|s
    · exact ((Bool.eq_false_iff.mp (low_never (x:=y₀.x) s)) g.needs).elim
    exact s
  have a : y₀.cost e.d e.solver = y₀.a.2.1.1^16 := by
    rw [Point.cost,units,ite_eq_left (show y₀.x.1 = true from g.active),ite_eq_left p]
  unfold Kit.tick Point.time bill
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [a,rate,basic,Nat.cast_pow]
  exact (show Meter.price δ y₀.a.2.1.1 y₀.N 16 e.E ≤
      Meter.price δ y₀.a.2.1.1 y₀.N 16 (e.E+1) from by
    unfold Meter.price
    have h : 0 ≤ Interval.rate δ y₀.a.2.1.1 y₀.N :=
      by unfold Interval.rate Route.multiplier; positivity
    rw [pow_succ (logFactor y₀.N:ℝ) e.E,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _)))

theorem Watching.bounded (g : Watching y₀) (e : Kit F δ) :
    Feed.price e.E e.solver y₀.data ≤ (41020*(8:ℕ)^e.E:ℕ)*e.tick y₀ := by
  have b := Feed.price_le e.issuer e.supply y₀.ok.view g.needs le_rfl y₀.size e.E
  push_cast
  exact b.trans ((Meter.repair_price y₀.ok.view.positive e.pos.le _ _).trans
    (mul_le_mul_of_nonneg_left (g.price e) (by positivity)))

end

/-! The old surface and the observed IDs determine all the new fields. -/
theorem Kit.kept (g : ∀ i, Watching (v i)) :
    Paced F (fun i => (v i).incoming) (fun i => Feed.snapshot e.solver (v i).data)
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have b := Feed.charged (x:=fun i => (v i).data) e.service e.pos e.small e.supply
    (fun i => (g i).needed)
  have y := (Paced.input (F:=F) (a:=fun i => (v i).incoming)
    (T:=fun i => e.tick (v i)) (Q:=fun i => (v i).lag)).snd.fst
  exact y.seq (constant_delay (b.grow (41020*8^e.E) (fun i => (g i).bounded e))
    8 (fun i => Feed.lag_le (v i).ok.view))

theorem Kit.raised (g : ∀ i, Watching (v i)) :
    Paced F (fun i => (v i).incoming)
      (fun i => port (v i).a (repriced e.solver (v i).a (v i).x))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have b := fun i => e.budget (v i)
  let z := fun i => Feed.bare (v i).incoming.2.1
  have t := Paced.input (F:=F) (a:=fun i => (v i).incoming)
    (T:=fun i => e.tick (v i)) (Q:=fun i => (v i).lag)
  have y := t.snd.fst
  have u := e.kept v g
  have q := (y.thenFixed Feed.fixed_bare b).thenPaid
    (pay_fresh (a:=fun i => (z i).1) b
      (fun i => (Nat.cast_le.mpr (v i).room.2).trans (e.room _ (g i).active))
      (fun i => (z i).2))
  have a := t.thenFixed (.bit true) b
  have f := y.fst.fst.pair (y.fst.snd.fst.pair (q.pair u.fst))
  exact a.pair ((f.pair u.snd.fst).pair u.snd.snd)

/-! Pay for an empty residual set by reading its membership array. -/
theorem Kit.empty (p : y₀.active = true) (g : y₀.needs ≠ true) (l : y₀.live ≠ true) :
    e.update y₀ = port y₀.a (idle y₀.x) := by
  unfold Kit.update Point.out Point.next
  rw [step,ite_eq_left (show y₀.x.1 = true from p),
    ite_eq_right (show interrupted y₀.a y₀.x ≠ true from g),
    ite_eq_right (show awake y₀.a y₀.x ≠ true from l)]

theorem Kit.regular (p : ∀ i, (v i).active = true) (q : ∀ i, (v i).needs ≠ true) :
    Paced F (fun i => (v i).incoming) (fun i => e.update (v i))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have b := e.bound v
  have y := pay_active v b (fun i => e.room _ (p i))
  apply Paced.split b (y.paced _)
  · let j := fun i : {i // (v i).live = true} => v i.val
    exact e.search j (fun i => ⟨p i.val,Bool.eq_false_iff.mpr (q i.val),i.property⟩)
  · let j := fun i : {i // (v i).live ≠ true} => v i.val
    exact (e.halt j).congr (fun i => (e.empty (p i.val) (q i.val) i.property).symm)

/-! An observation takes priority over an ordinary search. -/
theorem Kit.apply_reprice (p : Watching y₀) :
    e.update y₀ = port y₀.a (repriced e.solver y₀.a y₀.x) := by
  unfold Kit.update Point.out Point.next
  rw [step,ite_eq_left (show y₀.x.1 = true from p.active),
    ite_eq_left (show interrupted y₀.a y₀.x = true from p.needs)]

theorem Kit.awake (p : ∀ i, (v i).active = true) :
    Paced F (fun i => (v i).incoming) (fun i => e.update (v i))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have b := e.bound v
  have y := pay_watch v b (fun i => e.room _ (p i))
  apply Paced.split b (y.paced _)
  · let j := fun i : {i // (v i).needs = true} => v i.val
    have w : ∀ i, Watching (j i) := fun i => ⟨p i.val,i.property⟩
    exact (e.raised j w).congr (fun i => (e.apply_reprice (w i)).symm)
  · let j := fun i : {i // (v i).needs ≠ true} => v i.val
    exact e.regular j (fun i => p i.val) (fun i => i.property)

/-! A complete iteration, charged also on the idle branch. -/
theorem Kit.idle (p : y₀.active ≠ true) : e.update y₀ = y₀.incoming := by
  unfold Kit.update Point.out Point.next
  rw [step,ite_eq_right (show y₀.x.1 ≠ true from p)]
  rfl

theorem Kit.single :
    Paced F (fun i => (v i).incoming) (fun i => e.update (v i))
      (fun i => e.tick (v i)) (fun i => (v i).lag) := by
  have b := e.bound v
  have y : Paced F (fun i => (v i).incoming) (fun i => (v i).active)
      (fun i => e.tick (v i)) (fun i => (v i).lag) := Paced.input.fst
  apply Paced.split b y
  · let j := fun i : {i // (v i).active = true} => v i.val
    exact e.awake j (fun i => i.property)
  · let j := fun i : {i // (v i).active ≠ true} => v i.val
    have w : Paced F (fun i => (j i).incoming) (fun i => (j i).incoming)
        (fun i => e.tick (j i)) (fun i => (j i).lag) := Paced.input
    exact w.congr (fun i => (e.idle (y₀:=j i) i.property).symm)

/-! Every position of the count-bounded loop has a certified numerical model. -/
def Kit.place (e : Kit F δ) (y : Point F) (i : ℕ) : Point F :=
  {y with x := run e.d e.solver y.a y.x i
          ok := (y.ok.trace e.decode e.issuer e.supply y.size i).1}

def Kit.done (e : Kit F δ) (y : Point F) := finish e.d e.solver y.a y.x
def Kit.watches (e : Kit F δ) (y : Point F) := counts e.d e.solver y.a y.x (fuel y.a)
def Kit.amount (e : Kit F δ) (y : Point F) := total e.d e.solver y.a y.x (fuel y.a)
def Kit.tariff (e : Kit F δ) (y : Point F) :=
  (fuel y.a:ℝ) + rate δ y.a.2.1.1 y.N e.E (e.amount y)
def Kit.answer (e : Kit F δ) (y : Point F) := port y.a (e.done y)

theorem Kit.certified (y : Point F) :
    Certified y.a y.A y.c y.L y.N y.x (e.done y) (e.watches y) (e.amount y) :=
  y.ok.certified e.decode e.issuer e.supply y.size e.big y.range

theorem Kit.tariff_pos (y : Point F) : 1 ≤ e.tariff y :=
  (Nat.one_le_cast.mpr (show 0 < fuel y.a from Nat.succ_pos _)).trans
    (le_add_of_nonneg_right rate_pos)

theorem Kit.value (y : Point F) (i : ℕ) :
    e.tick (e.place y i) = bill δ y.a.2.1.1 y.N e.E (Guard.tick e.d e.solver y.a y.x i) := by
  rw [Guard.tick,run]
  rfl

/-! Charge the work of the iterations at their own measured lengths. -/
theorem sum_clock {m E : ℕ} (cost : ℕ → ℕ) :
    ∑ i ∈ range m, bill δ u N E (cost i) =
      (m:ℝ) + rate δ u N E (∑ i ∈ range m, cost i) := by
  simp only [bill,rate,basic,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    Nat.cast_sum,Finset.sum_mul]

theorem Kit.sum_tick (y : Point F) :
    ∑ i ∈ range (fuel y.a), e.tick (e.place y i) = e.tariff y := by
  simp only [Kit.value,sum_clock]
  rfl

theorem fixed_fuel :
    Fixed F (fun y : Port F => fuel y.2.1.1) := by
  have z := (Fixed.var (F:=F) (X:=Port F)).snd.fst.fst.fst
  exact ((z.fst.inc (.num 1)).times (((Fixed.num 2).times z.snd).inc (.num 1))).inc (.num 1)

theorem Kit.length (v : I → Point F) :
    Paced F (fun i => (v i).incoming) (fun i => fuel (v i).a)
      (fun i => e.tariff (v i)) (fun i => (v i).lag) :=
  (fixed_fuel.paid _ (fun _i => e.tariff_pos _)).paced _

/-! Execute the side-band scan with a single program for every size. -/
set_option maxHeartbeats 700000 in
theorem Kit.program :
    Paced F (fun i => (v i).incoming) (fun i => e.answer (v i))
      (fun i => e.tariff (v i)) (fun i => (v i).lag) := by
  let state := fun i j => (e.place (v i) j).incoming
  let u := fun i j => e.tick (e.place (v i) j)
  let n := fun i => fuel (v i).a
  have b : Budget (fun i => e.tariff (v i)) := fun i => e.tariff_pos _
  have l (i) : ∑ j ∈ range (n i), u i j ≤ (1:ℕ)*e.tariff (v i) := by
    rw [Nat.cast_one,one_mul]
    exact (e.sum_tick _).le
  have g : Paced F (fun i => (v i).incoming) (fun i => state i 0)
      (fun i => e.tariff (v i)) (fun i => (v i).lag) := Paced.input
  refine Paced.amortized (U:=u) (s:=state) b (fun _ _ _ => e.budget _)
    1 l (e.length v) g ?_
  let j := fun i : Tick n => e.place (v i.1) i.2.val
  have t := Paced.input (F:=F)
    (a:=fun i : Tick n => (((v i.1).incoming,i.2.val),state i.1 i.2.val))
    (T:=fun i => u i.1 i.2.val) (Q:=fun i => (v i.1).lag)
  exact t.snd.seq (e.single j)

end NR53.Branched.Rescan.Outer.Guard
