import Tests.NearRun
import Tests.QuotaRounds

/-!
# Requested and elapsed rounds beyond the square root

Use a grouped star at ℓ = 2k+1 and n = ℓ²-1. For all k ≥ 2 the
screen falls through, the short phases leave the increasing greedy
solution unchanged, and the long loop makes 2k-1 gains before its
one final miss. For each gain the routine runs k complete days and
one interrupted day, despite receiving a limit of n/2.

Theorem tight counts the scalar trace of a single uniform implementation.
Already the fixed sweeps in the initializer of the late searches cost
Ω(n + m √n log(2n)) on these inputs. This is an implementation-specific
bound. Theorem overcharge separately shows why using the full requested
limit in every per-call upper bound would lose this asymptotic order.
-/

namespace GMP.LongRun

open GMP.Outer GMP.Search GMP.Search.Ordered GMP.Search.Ordered.Input
open GMP.Search.Schedule GMP.Panels UMP
open GMP.FourStars.Calendar (Pass part entry installed Complete)
open GMP.NearCapacity GMP.NearCapacity.Star

set_option maxRecDepth 3000
set_option maxHeartbeats 500000

/-! First isolate the early exit in the actual synchronous loop. -/

section Prefix

variable {Q X Y : Type} (E : Rounds Q X Y ℕ) (d : Dims)
  {q : Q} {t : HitMark ℕ} {i k : ℕ}

private theorem after_miss (cold : (E.round ((i,d),q)).1.2.1 = false)
    (t : HitMark ℕ) (k : ℕ) :
    let y := E.round ((i,d),q)
    let z := part E d (i+1) k y.1.1 y.1.2
    part E d i (k+1) q t = (z.1,y.2+3+z.2) := by
  simp only [part, Cost.untilFrom, Rounds.body, cold, Bool.false_eq_true, ite_false]

private theorem after_hit (hot : (E.round ((i,d),q)).1.2.1 = true)
    (t : HitMark ℕ) (k : ℕ) :
    let y := E.round ((i,d),q)
    part E d i (k+1) q t = (y.1,y.2+2) := by
  simp only [part, Cost.untilFrom, Rounds.body, hot, ite_true]

private theorem one (t : HitMark ℕ) :
    (part E d i 1 q t).1.2.1 = (E.round ((i,d),q)).1.2.1 := by
  cases h : (E.round ((i,d),q)).1.2.1
  · rw [after_miss E d h]; exact h
  · rw [after_hit E d h]; exact h

/-- Joining two parts drops the extra guard at the end of the first. -/
private theorem append (miss : (part E d i k q t).1.2.1 = false) (p : ℕ) :
    let a := part E d i k q t
    let b := part E d (i+k) p a.1.1 a.1.2
    let c := part E d i (k+p) q t
    c.1 = b.1 ∧ c.2+1 = a.2+b.2 := by
  induction k generalizing i q t with
  | zero =>
    simp [part,Cost.untilFrom,Nat.add_comm]
  | succ k ih =>
    have cold : (E.round ((i,d),q)).1.2.1 = false := by
      cases hits : (E.round ((i,d),q)).1.2.1 with
      | false => rfl
      | true => simpa only [part,Cost.untilFrom,Rounds.body,hits,ite_true] using miss
    rw [after_miss E d cold] at miss
    have h := ih miss
    dsimp only at h ⊢
    rw [show k+1+p = k+p+1 by omega, after_miss E d cold, after_miss E d cold,
      show i+(k+1) = i+1+k by omega]
    exact ⟨h.1,by dsimp only; omega⟩

theorem interrupt (miss : (part E d i k q t).1.2.1 = false)
    (hit : (part E d i (k+1) q t).1.2.1 = true) {f : ℕ} (room : k < f) :
    let a := part E d i k q t
    let b := E.round ((i+k,d),a.1.1)
    b.1.2.1 = true ∧ part E d i f q t = (b.1,a.2+b.2+1) := by
  have first := (append E d miss 1).1
  dsimp only at first ⊢
  rw [first] at hit
  rw [one] at hit
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [show k+1+u = k+(u+1) by omega]
  have run := append E d miss (u+1)
  dsimp only at run
  rw [after_hit E d hit] at run
  exact ⟨hit, Prod.ext run.1 (by dsimp only at run; omega)⟩

end Prefix


/-! The number used in pricing is the one on the returned flag. -/

local notation "days" => FourStars.Calendar.visit

section Paid

variable {Z X Y : Type} {P : Plant Z X Y} {n m C k : ℕ}
  {G : Instance (Fin n) (Fin m)} {s : Selection m}

/-- A successful call made with the large limit. Its full first k
    days, last round and exact bill are those of the smaller call. -/
structure HitPrefix (P : Plant Z X Y) (G : Instance (Fin n) (Fin m))
    (s : Selection m) (k : ℕ) : Prop where
  complete : Complete P G s k
  day : let z := days P G s (n/2)
        z.1.2.1 = true ∧ z.1.2.2.1 = k
  same : days P G s (n/2) = days P G s (k+1)
  last : let a := days P G s k
         let b := P.visits.round ((k,dimensions G.matrix s),a.1.1)
         b.1.2.1 = true ∧ days P G s (n/2) = (b.1,a.2+b.2+1)

theorem ahead (all : P.Working C G) (size : Compact n m)
    (low : Lower G.matrix s (Driver.dist k)) (yes : Driver.Hit G.matrix k s)
    (room : k < n/2) : HitPrefix P G s k := by
  have prev := FourStars.Calendar.full P all size low
  obtain ⟨t,x,y,won⟩ := Schedule.date_of_hit low yes
  have mark := ((all.solves size).run s low.feasible (k+1) (by omega)).1.report.2
  rw [won,(P.engine.run_spec G s (k+1)).1] at mark
  have flag : (days P G s (k+1)).1.2.1 = true := congrArg Prod.fst mark
  have tag : (days P G s (k+1)).1.2.2.1 = k :=
    congrArg (fun a : HitMark ℕ => a.2.1) mark
  let d := dimensions G.matrix s
  let a := days P G s k
  let b := P.visits.round ((k,d),a.1.1)
  have eq (f : ℕ) (enough : k < f) :
      b.1.2.1 = true ∧ days P G s f = (b.1,a.2+b.2+1) := by
    have h := interrupt P.visits d (i:=0) (k:=k) (q:=entry P G s)
      (t:=P.visits.lower.miss) prev.1 flag enough
    rw [Nat.zero_add] at h
    exact h
  have same := (eq _ room).2.trans (eq (k+1) (by omega)).2.symm
  exact ⟨prev,by rw [same]; exact ⟨flag,tag⟩,same,eq _ room⟩

/-- The receipt for the search and its final projection. The 18
    operations cover the size and dimension calculations, bindings
    and the computation and use of the limit. -/
def receipt (P : Plant Z X Y) (G : Instance (Fin n) (Fin m)) (s : Selection m) :=
  let u := days P G s (n/2)
  let tag := Names.canonical (2*m+n,u.1.2)
  let v := P.finish u.1.1
  (P.init (board G s)).2 + u.2 + tag.2 + v.2 +
    (Calls.finish (v.1.1,v.1.2,tag.1)).2 + 18

theorem receipt_eq :
    (P.methods.next.run (board G s)).2 = receipt P G s := by
  have dim : Names.inputSizes ((board G s).1.1,(board G s).2.size) =
      ((2*m+n,dimensions G.matrix s),8) := by
    rw [Names.dimensions_eq,board,GMP.size_mask]
    exact Names.inputSizes_eq n m
  change ((Calls.nextCode P.engine.service).run (board G s)).2 = _
  rw [Calls.next_eq]
  change (P.engine.service.run (n/2,board G s)).2 +
    (Calls.finish (P.engine.service.run (n/2,board G s)).1).2+3 = _
  simp only [receipt, FourStars.Calendar.visit, entry, Plant.engine,
    Calls.Engine.service, Calls.Engine.run, Cost.size, Cost.bind, Cost.ret, Cost.frame, dim]
  omega

def tariff (C : ℕ) : ℝ := 4*((C : ℝ)+23001)+83+800

theorem paid (all : P.Working C G) (size : Compact n m) (hs : Independent G.matrix s) :
    let z := P.methods.next.run (board G s)
    let r := elapsed (n/2) (days P G s (n/2)).1.2
    z.1 = response G s (Search.next G.matrix s) ∧
      (z.2 : ℝ) ≤ tariff C * Time.search n m r := by
  have solve := all.solves size
  obtain ⟨agree,cost⟩ := solve.run _ hs (n/2) (by omega)
  obtain ⟨out,work⟩ := agree.finish hs
  let r := elapsed (n/2) (days P G s (n/2)).1.2
  have eq : elapsed (n/2) (P.engine.service.run (n/2,board G s)).1.2.2 = r := by
    rw [(P.engine.run_spec G s (n/2)).1]
    rfl
  rw [eq] at cost
  have cm : (m : ℝ) ≤ Time.search n m r := Calls.m_search size.npos _
  have cn : (n : ℝ) ≤ 4*m := by exact_mod_cast size.reduced
  have unit := GMP.Outer.one_search size.npos size.mpos r
  have overhead := Nat.cast_le (α := ℝ) |>.mpr work
  unfold Tree.capacity at overhead
  dsimp only
  change ((Calls.nextCode P.engine.service).run (board G s)).1 = _ ∧
    (↑((Calls.nextCode P.engine.service).run (board G s)).2 : ℝ) ≤ tariff C * Time.search n m r
  rw [Calls.next_eq]
  refine ⟨out,?_⟩
  change (↑((P.engine.service.run (n/2,board G s)).2 +
    (Calls.finish (P.engine.service.run (n/2,board G s)).1).2+3) : ℝ) ≤
      (4*((C:ℝ)+23001)+83+800) * Time.search n m r
  push_cast at overhead ⊢
  linarith only [overhead,cost,cm,cn,unit]

end Paid


/-! Record every selection handed to the terminal call, up to the first miss.
The last selection I is recorded separately. -/

section Journey

variable {Z X Y : Type} {P : Plant Z X Y} {n m C k : ℕ}
  {G : Instance (Fin n) (Fin m)} {s I : Selection m} {xs : List (Selection m)}

inductive Journey (P : Plant Z X Y) (G : Instance (Fin n) (Fin m))
    (k : ℕ) : Selection m → Selection m → List (Selection m) → Prop where
  | final {s : Selection m} (best : G.Maximum s)
      (last : (P.methods.next.run (board G s)).1 = (board G s,true))
      (full : Complete P G s (n/2)) : Journey P G k s s []
  | gain {s v I : Selection m} {xs : List (Selection m)}
      (low : Lower G.matrix s (Driver.dist k))
      (hit : (P.methods.next.run (board G s)).1 = (board G v,false))
      (win : Shortest G.matrix s v) (len : distance s v = Driver.dist k)
      (early : HitPrefix P G s k) (tail : Journey P G k v I xs) :
      Journey P G k s I (s :: xs)

theorem Journey.optimal (h : Journey P G k s I xs) : G.Maximum I := by
  induction h with
  | final best => exact best
  | gain _ _ _ _ _ _ ih => exact ih

theorem Journey.count (h : Journey P G k s I xs) : I.card = s.card + xs.length := by
  induction h with
  | final => rfl
  | gain _ _ win _ _ _ ih =>
    rw [List.length_cons, ih, win.1.2]
    omega

/-- No tie rule is needed. Whichever shortest gain is returned by
    next, it finishes one entire group and leaves the padding alone. -/
theorem build {t p d : ℕ} (all : P.Working C (graph k t p))
    (size : Compact (N k t p) (M k t p)) (room : k < N k t p / 2)
    (D : ℕ → Bool) (z : Fin p) (gap : (choose k t D z).card + d = 1 + t*(k+1)) :
    ∃ I xs, Journey P (graph k t p) k (choose k t D z) I xs ∧ xs.length = d := by
  induction d generalizing D with
  | zero =>
    have low := lower (k:=k) (t:=t) D z
    have best := attained z (legal D z) gap
    have none : ¬ ∃ I, Gain (graph k t p).matrix (choose k t D z) I := by
      rintro ⟨I,g⟩
      have upper := best.2 _ (((graph k t p).feasible_iff_independent I).mpr g.1)
      rw [g.2] at upper
      omega
    have far : Lower (graph k t p).matrix (choose k t D z) (Driver.dist (N k t p/2)) :=
      ⟨low.feasible, fun I g => (none ⟨I,g⟩).elim⟩
    refine ⟨_,[],.final best ?_ (FourStars.Calendar.full P all size far),rfl⟩
    have spec := Search.spec _ _ low.feasible
    have out := (paid all size low.feasible).1
    cases e : Search.next (graph k t p).matrix (choose k t D z) with
    | none => rw [e] at out; exact out
    | some I =>
      rw [e] at spec
      exact (none ⟨I,spec.1⟩).elim
  | succ d ih =>
    have low := lower (k:=k) (t:=t) D z
    have yes := ready (k:=k) (t:=t) D z (by omega)
    have start := ahead all size low yes room
    obtain ⟨w,win,len⟩ := yes
    have spec := Search.spec _ _ low.feasible
    have out := (paid all size low.feasible).1
    cases e : Search.next (graph k t p).matrix (choose k t D z) with
    | none =>
      rw [e] at spec
      exact (spec ⟨w,win⟩).elim
    | some v =>
      rw [e] at spec out
      have eq := le_antisymm ((spec.2 _ win).trans len.le) (low.length _ spec.1)
      have size' := spec.1.2
      have fe := ((graph k t p).feasible_iff_independent v).mpr spec.1.1
      have len' := eq.le
      rw [distance_card] at len'
      obtain ⟨g,_,_,up,_⟩ := shortest D z fe (by omega) len'
      rw [up] at size'
      obtain ⟨I,xs,tail,l⟩ := ih (Function.update D g true) (by omega)
      rw [← up] at tail
      exact ⟨I,_,.gain low out spec eq start tail,by rw [List.length_cons,l]⟩

end Journey


section Receipt

variable {Z X Y : Type} {P : Plant Z X Y} {n m C k f : ℕ}
  {G : Instance (Fin n) (Fin m)} {s I : Selection m} {xs : List (Selection m)}

def reached (P : Plant Z X Y) (G : Instance (Fin n) (Fin m)) (s : Selection m) :=
  elapsed (n/2) (days P G s (n/2)).1.2

def charge (P : Plant Z X Y) (G : Instance (Fin n) (Fin m))
    (xs : List (Selection m)) (I : Selection m) :=
  ((xs ++ [I]).map (receipt P G)).sum

theorem Journey.trace (h : Journey P G k s I xs) :
    (xs ++ [I]).map (reached P G) = List.replicate xs.length (k+1) ++ [n/2] := by
  induction h with
  | final _ _ full =>
    simp [reached,elapsed,full.1]
  | gain _ _ _ _ early _ ih =>
    simp only [List.cons_append, List.map_cons, ih, List.length_cons, List.replicate_succ]
    simp [reached, elapsed, early.day.1, early.day.2]

theorem Journey.work (h : Journey P G k s I xs)
    (all : P.Working C G) (size : Compact n m) :
    (charge P G xs I : ℝ) ≤
      tariff C * (xs.length * Time.search n m (k+1) + Time.search n m (n/2)) := by
  induction h with
  | @final s best _ full =>
    have bill := (paid all size ((G.feasible_iff_independent s).mp best.1)).2
    rw [receipt_eq] at bill
    simpa only [charge,List.nil_append,List.map_cons,List.map_nil,List.sum_nil,
      List.sum_cons,Nat.add_zero,List.length_nil,Nat.cast_zero,zero_mul,zero_add,
      elapsed,full.1,Bool.false_eq_true,ite_false] using bill
  | @gain s v I xs low _ _ _ early _ ih =>
    have bill := (paid all size low.feasible).2
    rw [receipt_eq,elapsed,early.day.1,ite_eq_left rfl,early.day.2] at bill
    simp only [charge,List.cons_append,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at ih ⊢
    linarith only [bill,ih]

theorem Journey.loop (h : Journey P G k s I xs) (room : xs.length < f) (i : ℕ) :
    Cost.untilFrom (fun _ => P.methods.next.run) f i (board G s) =
      (board G I, charge P G xs I + 3*xs.length+2) := by
  induction h generalizing f i with
  | final _ stop _ =>
    cases f with
    | zero => omega
    | succ f =>
      rw [Cost.untilFrom]
      simp only [stop,ite_true,charge,List.nil_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,List.length_nil,receipt_eq,Nat.add_zero,Nat.mul_zero]
  | gain _ hit _ _ _ _ ih =>
    cases f with
    | zero => omega
    | succ f =>
      have rest := ih (Nat.lt_of_succ_lt_succ room) (i+1)
      rw [Cost.untilFrom]
      simp only [hit,Bool.false_eq_true,ite_false,rest,charge,List.cons_append,
        List.map_cons,List.sum_cons,List.length_cons,receipt_eq,Prod.mk.injEq,true_and]
      omega

theorem Journey.terminal (h : Journey P G k s I xs) (room : xs.length ≤ n/2)
    (a : Shelf.Programs) :
    Outer.terminal (Capped.wrap (Shelf.backend a P.methods)) (board G s) =
      (board G I, charge P G xs I + 3*xs.length+6) := by
  have run := h.loop (Nat.lt_succ_of_le room) 0
  change Cost.bind (fuel n)
      (fun f => Cost.repeatUntil f (fun _ => P.methods.next.run) (board G s)) = _
  simp only [fuel_eq, Cost.bind, Cost.repeatUntil, run, Prod.mk.injEq,true_and]
  omega

end Receipt


/-! Empty short phases. The adapter's adjusted quota and the cost
    of computing it are included even for an unproductive table. -/

section ShortPhases

variable {n m i k c : ℕ} {C : ℝ} {p : Backend}
  {G : Instance (Fin n) (Fin m)} {s : Selection m}

structure EmptyPhase (p : Backend) (n : ℕ) (b : Outer.Board) (j : ℕ) : Prop where
  cap : 0 < Capped.cap n j
  table : (p.table.run (Capped.params n (Driver.dist j),b)).1 = (b,false)
  fresh : (p.probe.run (Driver.dist j,b)).1 = (b,false)

theorem quiet (h : Capped.Laws p G c C) (low : Lower G.matrix s (Driver.dist k))
    (earlier : Driver.layerCount n < k) (bound : i < Driver.layerCount n) :
    EmptyPhase p n (board G s) (i+1) := by
  have fit := short_index (n:=n) (i:=i) (f:=0) (by omega)
  have le : Driver.dist (i+1) < Driver.dist k := by unfold Driver.dist; omega
  have here : Lower G.matrix s (Driver.dist (i+1)) :=
    ⟨low.feasible,fun I g => le.le.trans (low.length I g)⟩
  obtain ⟨o,law,res,_⟩ := h.table _ _ fit here
  have cmp := low.comparison law.move.feasible
  rw [law.move.count,Nat.add_sub_cancel_left,law.move.dist] at cmp
  have none : o.entry.wins = 0 := Nat.eq_zero_of_not_pos (fun pos =>
    (Nat.mul_lt_mul_of_pos_left le pos).not_ge cmp)
  have move := law.move
  rw [none] at move
  have pos := Capped.cap_pos fit.2
  have empty : o.entry.full = false := by
    cases f : o.entry.full
    · rfl
    have := law.reached f
    omega
  obtain ⟨back,test,_⟩ := h.probe _ _ fit here
  refine ⟨pos,?_,Prod.ext back (Bool.eq_false_iff.mpr ?_)⟩
  · rw [res,← move.zero,empty]
  intro hit
  obtain ⟨I,g,len⟩ := test.mp hit
  exact le.not_ge (len ▸ low.length I g)

def phasePrice (p : Backend) (n : ℕ) (b : Outer.Board) (i : ℕ) :=
  let ℓ := Driver.dist (i+1)
  (p.table.run (Capped.params n ℓ,b)).2 + (p.probe.run (ℓ,b)).2 +
    (Capped.choose (params n ℓ,b)).2 + (configure n ℓ).2 + 17

theorem EmptyPhase.price {b : Outer.Board} (h : EmptyPhase p n b (i+1))
    (pos : 0 < n) (size : b.1.1 = n) :
    Outer.phase (Capped.wrap p) i b =
      (b,phasePrice p n b i) := by
  let ℓ := Driver.dist (i+1)
  have same := (Capped.table_spec p n ℓ b size).1
  have stop : Series (Capped.wrap p) (params n ℓ) b b [] :=
    .done (same.trans h.table) h.fresh
  have eq := stop.phase (i:=i) pos size (by simp)
  have adapter : ((Capped.wrap p).table.run (params n ℓ,b)).2 =
      (Capped.choose (params n ℓ,b)).2 + (p.table.run (Capped.params n ℓ,b)).2 + 1 := by
    change (Capped.table p (params n ℓ,b)).2 = _
    rw [Capped.table,Cost.bind_cost,(Capped.choose_spec n ℓ b size).1]
    rfl
  rw [eq]
  simp only [Series.bill,List.sum_nil,List.length_nil,Prod.mk.injEq,true_and,phasePrice]
  have probe : (Capped.wrap p).probe = p.probe := rfl
  rw [probe,adapter]
  unfold ℓ
  rw [show (params n (Driver.dist (i+1))).1 = Driver.dist (i+1) from rfl]
  omega

end ShortPhases


section ShortBill

variable {n m f : ℕ} {p : Backend} {b : Outer.Board}

def before (p : Backend) (n : ℕ) (b : Outer.Board) (f : ℕ) :=
  ((List.range f).map (phasePrice p n b)).sum + 2*f + 1

theorem short_loop (pos : 0 < n) (size : b.1.1 = n)
    (empty : ∀ i < Driver.layerCount n, EmptyPhase p n b (i+1))
    (bound : f ≤ Driver.layerCount n) :
    Cost.loop f (Outer.phase (Capped.wrap p)) b = (b,before p n b f) := by
  induction f with
  | zero => simp [before]
  | succ f ih =>
    have step := (empty _ bound).price pos size
    rw [Cost.loop_succ,ih (by omega)]
    simp only [step, before, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton, Prod.mk.injEq,true_and]
    omega

def shortPrice (p : Backend) (n : ℕ) (b : Outer.Board) :=
  (Outer.count n).2 + before p n b (Driver.layerCount n) + 1

theorem short_run (pos : 0 < n) (size : b.1.1 = n)
    (empty : ∀ i < Driver.layerCount n, EmptyPhase p n b (i+1)) :
    Outer.short (Capped.wrap p) b = (b,shortPrice p n b) := by
  simp only [Outer.short,Cost.bind,size,(count_spec n).1,short_loop pos size empty le_rfl,
    shortPrice]

end ShortBill


/-! In this family the reduction keeps every pair and every vertex.
The mask can be followed through the scatter even if more than one
maximum forest exists. -/

section Wrapper

open Reduction.ArrayCode

private theorem map_self {v m : ℕ} (eq : v = m) (e : Fin v ↪o Fin m)
    (a : Array Bool) :
    Finset.map e.toEmbedding (GMP.decode v a) = GMP.decode m a := by
  subst v
  have size : (Finset.univ : Finset (Fin m)).card = m := by simp
  have fixed : ⇑e = id :=
    (Finset.orderEmbOfFin_unique size (fun i => Finset.mem_univ (e i)) e.strictMono).trans
      (Finset.orderEmbOfFin_unique size (fun i => Finset.mem_univ (id i)) strictMono_id).symm
  ext i
  simp [Finset.mem_map,fixed]

end Wrapper


section WrapperCost
open Reduction.ArrayCode

private theorem restore_body {n m : ℕ} (G : Instance (Fin n) (Fin m)) (q : GMP.Compact.Body)
    (pos : 0 < m) (kept : G.retained.card = m)
    (same : GMP.encode G.pack.reduced = GMP.encode G)
    (sz : (q (GMP.encode G)).1.size = m) :
    (GMP.Compact.outer q (GMP.encode G)).1 = (q (GMP.encode G)).1 := by
  let a := (q (GMP.encode G)).1
  have h := (compress_spec G).1
  have rep := (import_spec (m:=G.retained.card) (a:=a) (sz.trans kept.symm)).1
  have lift := (export_spec (lift_spec G h rep).1).1
  have lock : G.pack.lift (GMP.decode G.retained.card a) = GMP.decode m a :=
    map_self kept (G.retained.orderEmbOfFin rfl) a
  rw [lock] at lift
  have back := lift.trans (FourStars.readout sz).symm
  have ne : G.retained.card ≠ 0 := by omega
  unfold GMP.encode at same ⊢
  simp only [GMP.Compact.outer,wrap,Reduction.ArrayCode.finish,Cost.branch,noSlots_eq G h,
    ne,decide_false,Bool.false_eq_true,ite_false,Cost.bind_val,Cost.frame,h.graph,
    same,GMP.Compact.inside]
  exact back


def overhead (n m r : ℕ) := 131 + 65*n + 633*m + 3*r

theorem through {n m : ℕ} (G : Instance (Fin n) (Fin m)) (q : GMP.Compact.Body)
    (pos : 0 < m) (active : G.active.card = n) (kept : G.retained.card = m)
    (same : GMP.encode G.pack.reduced = GMP.encode G)
    {I : Selection m} {b : ℕ} (bill : q (GMP.encode G) = (GMP.mask I,b)) :
    GMP.Compact.outer q (GMP.encode G) = (GMP.mask I,overhead n m I.card + b) := by
  have sz : (q (GMP.encode G)).1.size = m := by rw [bill,size_mask]
  have out := (restore_body G q pos kept same sz).trans (congrArg Prod.fst bill)
  have work := GMP.Compact.exact_outer G q (by rw [same,kept]; exact fun _ => sz)
  have ne : m ≠ 0 := pos.ne'
  refine Prod.ext out ?_
  change (GMP.Compact.outer q (GMP.encode G)).2 = overhead n m I.card + b
  unfold GMP.encode at same bill
  rw [work,out,decode_mask,GMP.Compact.term,same,bill,active,kept,
    ite_eq_right ne,ite_eq_right ne,overhead]
  dsimp only
  omega

end WrapperCost


/-! Exact dimensions and floors. The deficit attains the residual
    packing bound at the very first odd length above the square root. -/

abbrev groups (k : ℕ) := 2*k-1
abbrev vertices (k : ℕ) := N k (groups k) (2*k)
abbrev labels (k : ℕ) := M k (groups k) (2*k)
abbrev family (k : ℕ) := graph k (groups k) (2*k)
def seed (k : ℕ) (hk : 2 ≤ k) : Selection (labels k) :=
  choose k (groups k) (fun _ => false) (endpad (show 0 < 2*k by omega) false)

structure Sizes (k : ℕ) : Prop where
  square : vertices k + 1 = (Driver.dist k)^2
  pairs : labels k + Driver.dist k = vertices k
  root : Nat.sqrt (vertices k) = 2*k
  cutoff : Driver.layerCount (vertices k) = k-1
  limit : vertices k / 2 = 2*k*(k+1)
  room : k < vertices k / 2
  fuel : groups k < vertices k / 2 + 1
  packing : (vertices k-1)/(Driver.dist k+1) = groups k
  maximum : 1 + groups k*(k+1) = k*(2*k+1)
  requested : (groups k+1)*(vertices k/2) = k*vertices k
  elapsed : groups k*(k+1) + vertices k/2 = vertices k - (k+1)
  separation : k*(vertices k-(k+1)) < k*vertices k

theorem sizes {k : ℕ} (hk : 2 ≤ k) : Sizes k := by
  have arith : vertices k = 4*k*(k+1) ∧
      vertices k + 1 = (Driver.dist k)^2 ∧ labels k + Driver.dist k = vertices k ∧
      1 + groups k*(k+1) = k*(2*k+1) ∧
      groups k*(Driver.dist k+1) + (2*k+2) = vertices k ∧
      groups k*(k+1) + (k+1) = 2*k*(k+1) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [vertices,labels,N,M,groups,Driver.dist,
      show 2*(2+u)-1 = 3+2*u by omega]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
  obtain ⟨v,sq,e,best,gap,steps⟩ := arith
  have half : vertices k = 2*k*(k+1)*2 := by rw [v]; ring
  have lim : vertices k/2 = 2*k*(k+1) := by omega
  have root : Nat.sqrt (vertices k) = 2*k := by
    refine Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr ?_)) (Nat.le_sqrt.mpr ?_)
    · change vertices k < Driver.dist k * Driver.dist k
      rw [← pow_two,← sq]
      omega
    · rw [v]; nlinarith
  have room : k < vertices k/2 := by rw [lim]; nlinarith
  have fuel : groups k < vertices k/2+1 := by rw [lim]; unfold groups; nlinarith
  have packing : (vertices k-1)/(Driver.dist k+1) = groups k := by
    apply Nat.div_eq_of_lt_le
    · omega
    rw [Nat.add_mul, one_mul,show Driver.dist k+1 = 2*k+2 by unfold Driver.dist; omega]
    rw [show Driver.dist k+1 = 2*k+2 by unfold Driver.dist; omega] at gap
    omega
  refine ⟨sq,e,root,?_,lim,room,fuel,packing,best,?_,by omega,?_⟩
  · rw [Driver.layerCount,root]
    omega
  · rw [show groups k+1 = 2*k by unfold groups; omega,lim,v]
    ring
  · exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)


/-! Since this star has at least two pendant labels sharing their
    first spoke, no feasible choice can span all spokes. Thus the two
    extra spanning tests also fail, independently of the tie order. -/

section NoSpan

open Finset

variable {k t p : ℕ}

private theorem tip_unique {i : Fin p} {x : Star.Id k t p} {b : Bool}
    (ev : tip x b = tip (.inr i) true) : x = .inr i := by
  rcases x with x | j
  · cases ev
  cases b with
  | false =>
    have : (0 : Fin (p+1)) = i.succ := Sum.inr.inj ev
    exact (Fin.succ_ne_zero i this.symm).elim
  | true => exact congrArg Sum.inr (Fin.succ_injective _ (Sum.inr.inj ev))

theorem no_span (hp : 2 ≤ p) {J : Pick k t p} (ok : (graph k t p).Feasible J) :
    ¬ SpanCheck.Spans (graph k t p) J := by
  intro cover
  have required (i : Fin p) : label (.inr i : Star.Id k t p) ∈ J := by
    by_contra absent
    let e : Star.Id k t p := .inr i
    let w := (vertex (tip e true)).succ
    have nz : (0 : Fin (N k t p)) ≠ w := (Fin.succ_ne_zero _).symm
    have done : (graph k t p).incidence (label e,true) w = 0 := by
      have inSpan := cover (label e,true)
      unfold Greedy.space at inSpan
      generalize (graph k t p).incidence (label e,true) = y at inSpan ⊢
      induction inSpan using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨⟨r,b⟩,hr,rfl⟩ := h
        have other : (vertex (tip (label.symm r) b)).succ ≠ w := by
          intro eq
          have v := vertex.injective (Fin.succ_injective _ eq)
          have yes := Instance.mem_positions.mp hr
          have hit : label (label.symm r) ∈ J := by simpa using yes
          rw [tip_unique v] at hit
          exact absent hit
        simp [Instance.incidence,Instance.endsAt,graph,nz,other]
      | zero => rfl
      | add _ _ _ _ a b => simp [a,b]
      | smul _ _ _ h => simp [Pi.smul_apply,h]
    simp [Instance.incidence,Instance.endsAt,graph,nz,show (vertex (tip e true)).succ = w from rfl]
      at done
  have hit := (valid J).mp ok _ _ (required ⟨0,by omega⟩) (required ⟨1,by omega⟩)
    false false rfl
  have bad := congrArg Fin.val (Sum.inr.inj hit)
  exact Nat.zero_ne_one bad

end NoSpan


section Decisions

variable {k : ℕ} (hk : 2 ≤ k)

include hk

/-- Even the already optimal decreasing scan has no conclusive
    size certificate. Neither spanning pass can succeed, and the
    bounded enumeration is bypassed when L is below the label count. -/
theorem continue_all {L : ℕ} (small : L < labels k) :
    (Shortcut.probe (Shortcut.tests L) (GMP.encode (family k))).1 =
      .inr (GMP.encode (family k)) := by
  have start := (passes (groups k) (show 0 < k by omega) (show 3 ≤ 2*k by omega)).1
  obtain ⟨x,fx,⟨a,eq,_,first⟩,_⟩ := SpanCheck.front_spec false (family k)
  obtain ⟨y,fy,⟨b,eq',_,second⟩,_⟩ := SpanCheck.front_spec true (family k)
  have no : a = false := Bool.eq_false_iff.mpr ((no_span (by omega) fx).comp eq.mp)
  have no' : b = false := Bool.eq_false_iff.mpr ((no_span (by omega) fy).comp eq'.mp)
  obtain ⟨z,_,last,_⟩ := Enumerate.front_spec L (family k)
  simp only [Shortcut.tests,Shortcut.stages,Shortcut.probe,start,first,second,last,
    no,no',Bool.false_eq_true,ite_false,decide_eq_true_eq,ite_eq_right small.not_ge]

theorem compact_miss {L : ℕ} (small : L < labels k) :
    (GMP.Compact.probe L (GMP.encode (family k))).1 =
      .inr ((GMP.Compact.packed (family k)).1,GMP.encode (family k)) := by
  have retained : (family k).retained.card = labels k := by simp [family,Star.retained]
  have seen := continue_all hk small
  have reduced := unchanged k (groups k) (show 0 < 2*k by omega)
  rw [GMP.Compact.decision,retained,ite_eq_right (by omega : labels k ≠ 0)]
  simp only [GMP.Compact.suspend,GMP.Compact.innerLog,reduced,seen]

theorem start_price :
    let x := GMP.encode (family k)
    (Screen.front.eval x).2.length + 2 =
      31 + 10*vertices k + 96*labels k + 33*(k*(2*k+1)) +
      7*Screen.totalDepth x (labels k) (labels k) := by
  have proof := passes (groups k) (show 0 < k by omega) (show 3 ≤ 2*k by omega)
  have price := Screen.exact_price (family k)
  dsimp only at price
  rw [proof.1,decode_mask,proof.2.2.1,(sizes hk).maximum] at price
  exact price

end Decisions


/-! Relate the long history to the complete public solver. -/

section Invoice

variable {Z X Y : Type} {P : Plant Z X Y} {a : Shelf.Programs}
    {k : ℕ} {hk : 2 ≤ k} {I : Selection (labels k)}
    {xs : List (Selection (labels k))}

def reducedFee (P : Plant Z X Y) (a : Shelf.Programs) (hk : 2 ≤ k)
    (I : Selection (labels k)) (xs : List (Selection (labels k))) :=
  (Greedy.routine.run (GMP.encode (family k))).2 +
    shortPrice (Shelf.backend a P.methods) (vertices k) (board (family k) (seed k hk)) +
    charge P (family k) xs I + 3*xs.length + 9

def totalFee (P : Plant Z X Y) (a : Shelf.Programs) (hk : 2 ≤ k)
    (I : Selection (labels k)) (xs : List (Selection (labels k))) :=
  overhead (vertices k) (labels k) (k*(2*k+1)) + reducedFee P a hk I xs

structure History (P : Plant Z X Y) (a : Shelf.Programs) (hk : 2 ≤ k)
    (I : Selection (labels k)) (xs : List (Selection (labels k))) : Prop where
  start : (Greedy.routine.run (GMP.encode (family k))).1 = board (family k) (seed k hk)
  card : (seed k hk).card = 1 + groups k*k
  prior : ∀ i < Driver.layerCount (vertices k),
    EmptyPhase (Shelf.backend a P.methods) (vertices k) (board (family k) (seed k hk)) (i+1)
  scans : ∀ i < Driver.layerCount (vertices k),
    Complete P (family k) (seed k hk) (i+1) ∧ Complete P (family k) (seed k hk) (i+2)
  long : Journey P (family k) k (seed k hk) I xs
  length : xs.length = groups k

theorem History.maximum (h : History P a hk I xs) : I.card = k*(2*k+1) := by
  rw [h.long.count,h.card,h.length,← (sizes hk).maximum,Nat.mul_add,Nat.mul_one,add_assoc]

theorem History.reduced (h : History P a hk I xs) :
    reduceRun (Capped.wrap (Shelf.backend a P.methods)) (GMP.encode (family k)) =
      (GMP.mask I,reducedFee P a hk I xs) := by
  have room : xs.length ≤ vertices k/2 :=
    Nat.le_of_lt_succ (h.length ▸ (sizes hk).fuel)
  have pos : 0 < vertices k := Nat.succ_pos _
  have empty := short_run pos rfl h.prior
  simp only [reduceRun,Cost.bind,h.start,empty,h.long.terminal room a,Cost.ret,
    reducedFee,Prod.mk.injEq,show (board (family k) I).2 = GMP.mask I from rfl,true_and]
  omega

theorem History.original (h : History P a hk I xs) :
    (Capped.solver (Shelf.backend a P.methods)).run (GMP.encode (family k)) =
      (GMP.mask I,totalFee P a hk I xs) := by
  have pos : 0 < 2*k := by omega
  have run := through (family k) (reduceRun (Capped.wrap (Shelf.backend a P.methods)))
    (by unfold M; omega) (by simp [family,Star.active k (groups k) pos])
    (by simp [family,Star.retained]) (unchanged _ _ pos) h.reduced
  rw [h.maximum] at run
  exact run

theorem History.rounds (h : History P a hk I xs) :
    let inputs := xs ++ [I]
    inputs.length*(vertices k/2) = k*vertices k ∧
    (inputs.map (reached P (family k))).sum = vertices k - (k+1) ∧
    k*(inputs.map (reached P (family k))).sum < inputs.length*(vertices k/2) := by
  have sz := sizes hk
  have r := h.long.trace
  change (xs ++ [I]).map (reached P (family k)) =
    List.replicate xs.length (k+1) ++ [vertices k/2] at r
  simp only [r,List.sum_append,List.sum_replicate,smul_eq_mul,List.sum_singleton,
    List.length_append,List.length_singleton,h.length,sz.requested,sz.elapsed]
  exact ⟨trivial,trivial,sz.separation⟩

end Invoice


section Build

variable {Z X Y : Type} {P : Plant Z X Y} {a : Shelf.Programs}
    {k c C : ℕ} {K : ℝ}

/-- No dependence on the input dimensions is introduced when specializing
    the charged local search. -/
theorem small (hk : 2 ≤ k) : Schedule.Compact (vertices k) (labels k) := by
  have pos : 0 < 2*k := by omega
  have dense := (family k).active_le_four
  have simple := (family k).retained_le_fourth
  simp only [family,Star.active _ _ pos,Star.retained,Finset.card_univ,Fintype.card_fin]
    at dense simple
  exact ⟨Nat.succ_pos _,by unfold labels M; omega,dense,simple⟩

theorem observed (hk : 2 ≤ k) (laws : Capped.Implements (Shelf.backend a P.methods) c K)
    (all : P.Working C (family k)) :
    ∃ I xs, History P a hk I xs := by
  have pos : 0 < 2*k := by omega
  let z := endpad pos false
  have h := certified_laws laws k (groups k) pos
  have ready := passes (groups k) (show 0 < k by omega) (show 3 ≤ 2*k by omega)
  have start : (Greedy.routine.run (GMP.encode (family k))).1 =
      board (family k) (seed k hk) := by
    have e := first (groups k) (show 0 < k by omega) (show 3 ≤ 2*k by omega)
    unfold firstBoard at e
    rw [unchanged _ _ pos] at e
    exact e
  have count : (seed k hk).card = 1 + groups k*k := ready.2.2.2.2.2
  have gap : (seed k hk).card + groups k = 1 + groups k*(k+1) := by
    rw [count,Nat.mul_add,Nat.mul_one,add_assoc]
  have low : Lower (family k).matrix (seed k hk) (Driver.dist k) :=
    lower (fun _ => false) z
  have size := small hk
  have sz := sizes hk
  obtain ⟨I,xs,path,length⟩ :=
    build all size sz.room (fun _ => false) z gap
  refine ⟨I,xs,start,count,fun i bound => quiet h low ?_ bound,?_,path,length⟩
  · rw [sz.cutoff]
    omega
  intro i bound
  have days_ok (j : ℕ) (le : j ≤ k) : Complete P (family k) (seed k hk) j :=
    FourStars.Calendar.full P all size ⟨low.feasible,fun T g =>
      le_trans (by unfold Driver.dist; omega) (low.length T g)⟩
  rw [sz.cutoff] at bound
  exact ⟨days_ok _ (by omega),days_ok _ (by omega)⟩

theorem installed_work {k : ℕ} (hk : 2 ≤ k) :
    installed.Working (Amort.coefficient+1500000) (family k) :=
  fun _ hs => ⟨_,Service.funded (Forge.works Amort.priced) (small hk) hs⟩

end Build


/-! The reached-day account retains a U3 bound. On the same family,
    even the requested-day term alone has no such uniform bound. -/

section Growth

open GMP.Time

/-- Includes one extra unit in the round term for every search, as
    required by Time.search, including the last unsuccessful one. -/
noncomputable def allowanceForLong (k : ℕ) : ℝ :=
  (2*k : ℝ) * (labels k * W (vertices k)) +
    ((vertices k + k - 1 : ℕ) : ℝ)*scale (vertices k) (1/4)

theorem expand {k : ℕ} (hk : 2 ≤ k) :
    (groups k : ℝ) * Time.search (vertices k) (labels k) (k+1) +
      Time.search (vertices k) (labels k) (vertices k/2) = allowanceForLong k := by
  have h := sizes hk
  have total : groups k*(k+1+1)+(vertices k/2+1) = vertices k + k - 1 := by
    rw [Nat.mul_add _ (k+1),Nat.mul_one]
    have exactDays := h.elapsed
    have enough := h.room
    unfold groups at *
    omega
  have count : groups k + 1 = 2*k := by unfold groups; omega
  have day : (groups k : ℝ)*((↑(k+1 : ℕ) : ℝ)+1)+((↑(vertices k/2 : ℕ) : ℝ)+1) =
      ↑(vertices k + k - 1 : ℕ) := by exact_mod_cast total
  have calls : (groups k : ℝ)+1 = 2*k := by exact_mod_cast count
  unfold allowanceForLong Time.search
  rw [← day,← calls]
  ring

theorem root_bounds {k : ℕ} (hk : 2 ≤ k) :
    (2*k : ℝ) ≤ Real.sqrt (vertices k) ∧ Real.sqrt (vertices k) ≤ (3*k : ℝ) := by
  have square := (sizes hk).square
  unfold Driver.dist at square
  have left : (2*k)^2 ≤ vertices k := by nlinarith
  have right : vertices k ≤ (3*k)^2 := by nlinarith
  constructor
  · have le := Real.sqrt_le_sqrt (show ((2*k : ℝ)^2) ≤ vertices k by exact_mod_cast left)
    rwa [Real.sqrt_sq (by positivity)] at le
  · have le := Real.sqrt_le_sqrt (show (vertices k : ℝ) ≤ (3*k : ℝ)^2 by exact_mod_cast right)
    rwa [Real.sqrt_sq (by positivity)] at le

theorem allowance_le {k : ℕ} (hk : 2 ≤ k) :
    allowanceForLong k ≤ 9 * core (vertices k) (labels k) := by
  have root := (root_bounds hk).1
  have paid := small hk
  have w := W_one paid.npos
  have round : vertices k + k - 1 ≤ 8 * labels k := by
    have fit := paid.reduced
    have room := (sizes hk).room
    omega
  have coeff : (↑(vertices k+k-1 : ℕ) : ℝ) ≤ 8 * ((labels k:ℝ) * W (vertices k)) :=
    (show (↑(vertices k+k-1 : ℕ) : ℝ) ≤ 8 * labels k by exact_mod_cast round).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Nat.cast_nonneg _) w) (by norm_num))
  have q := (scale_mono paid.npos (show (1/4:ℝ) ≤ 1/2 by norm_num)).trans_eq (scale_sqrt _)
  have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (labels k)) (W_nonneg (vertices k))
  have first := mul_le_mul_of_nonneg_right root pos
  have second := mul_le_mul coeff q (scale_nonneg _ _) (mul_nonneg (by norm_num) pos)
  unfold allowanceForLong core
  linarith only [first,second]

end Growth


section Requested

open GMP.Time

private theorem target_estimate {k : ℕ} (hk : 2 ≤ k) :
    Time.target (vertices k) (labels k) ≤ 7 * k * vertices k * W (vertices k) := by
  have n := (small hk).npos
  have w := W_one n
  have km : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have le : (labels k:ℝ) ≤ vertices k := by
    exact_mod_cast (show labels k ≤ vertices k by have := (sizes hk).pairs; omega)
  have lg : Real.log (2*(vertices k:ℝ)) ≤ 2 * W (vertices k) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      log_le_W n,w]
  have lp : 0 ≤ Real.log (2*(vertices k:ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*vertices k by omega))
  have main := mul_le_mul
    (mul_le_mul le (root_bounds hk).2 (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    lg lp (by positivity)
  have startup := mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le km w) (Nat.cast_nonneg (α:=ℝ) (vertices k))
  unfold Time.target
  linarith only [main,startup]

/-- Even the round term *by itself*, when computed on the limit
    supplied to each next call, exceeds every constant times the
    target for all sufficiently large members of the family. -/
theorem overcharge (A : ℝ) (pos : 0 ≤ A) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      A * Time.target (vertices k) (labels k) <
        (((groups k+1)*(vertices k/2) : ℕ) : ℝ)*scale (vertices k) (1/4) := by
  obtain ⟨D,_,absorb⟩ := Time.absorb 1 (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨z,lt⟩ := exists_nat_gt ((7*A*D)^8)
  refine ⟨max 2 z,le_max_left _ _,?_⟩
  intro k large
  have hk := (le_max_left 2 z).trans large
  have sz := sizes hk
  have n := (small hk).npos
  have t : (7*A*D)^8 < (vertices k : ℝ) :=
    lt.trans_le (Nat.cast_le.mpr ((le_max_right 2 z).trans
      (large.trans (by have := sz.room; omega))))
  have high : 7*A*D < scale (vertices k) (1/8) := by
    apply lt_of_pow_lt_pow_left₀ 8 (scale_nonneg _ _)
    rw [scale_pow,show (1/8:ℝ)*↑(8:ℕ) = 1 by norm_num,scale_one]
    exact t
  have w := absorb _ n
  rw [pow_one] at w
  have v := mul_lt_mul_of_pos_right high (scale_pos n (1/8))
  rw [scale_mul n,show (1/8:ℝ)+1/8=1/4 by norm_num] at v
  have posk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [sz.requested,Nat.cast_mul]
  calc
    _ ≤ A*(7*k*vertices k*W (vertices k)) := mul_le_mul_of_nonneg_left (target_estimate hk) pos
    _ ≤ A*(7*k*vertices k*(D * scale (vertices k) (1/8))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by positivity)) pos
    _ = (k:ℝ)*vertices k * (7*A*D * scale (vertices k) (1/8)) := by ring
    _ < _ := mul_lt_mul_of_pos_left v (by positivity)

end Requested


/-! A trace of the scalar program. It is also possible to put the four
    tests and a separate simplification pass in front of the same code.
    The extra wrapper and each attempted test are included in that case. -/

section Trace

open Execution

variable {k : ℕ} {q : GraphicCode} {I : Selection (labels k)}

private theorem still_open (p : GraphicCode) (x : GMP.Input)
    (z : Execution.Log GMP.Compact.Result) (ids : Array ℕ) (a : Array Bool)
    (miss : z.1 = .inr (ids,x)) (ans : (p.eval x).1 = a) :
    (GMP.Compact.resume GMP.Compact.back p z).2 =
      z.2 ++ ((p.eval x).2 ++ .assign :: (GMP.Compact.back ids a).2) := by
  simp only [GMP.Compact.resume,miss,GMP.Compact.delay,Execution.join,ans]

private theorem inner_run {n m L : ℕ} (p : GraphicCode) (H : Instance (Fin n) (Fin m))
    (miss : (Shortcut.probe (Shortcut.tests L) (GMP.encode H)).1 = .inr (GMP.encode H)) :
    GMP.Compact.innerBody L p (GMP.encode H) =
      ((p.eval (GMP.encode H)).1, (Shortcut.formula L m (GMP.encode H)).sum +
        (p.eval (GMP.encode H)).2.length) := by
  simp only [GMP.Compact.innerBody,Shortcut.execution,Shortcut.finish,miss,erase,
    List.length_append,GMP.Compact.probe_length]

def extendedEvents (L : ℕ) (q : GraphicCode) (k : ℕ) (I : Selection (labels k)) :=
  let x := GMP.encode (family k)
  let ids := (GMP.Compact.packed (family k)).1
  (GMP.Compact.probe L x).2 ++
    ((q.eval x).2 ++ .assign :: (GMP.Compact.back ids (GMP.mask I)).2)

theorem extended (hk : 2 ≤ k) (out : (q.eval (GMP.encode (family k))).1 = GMP.mask I)
    (L : ℕ) (small : L < labels k) :
    let x := GMP.encode (family k)
    let es := extendedEvents L q k I
    (GMP.Compact.algorithm L q).Executes x (GMP.mask I,es) ∧
    es.length = overhead (vertices k) (labels k) I.card +
      ((Shortcut.formula L (labels k) x).sum + (q.eval x).2.length) := by
  have missed := continue_all hk small
  have inner : GMP.Compact.innerBody L q (GMP.encode (family k)) =
      (GMP.mask I,(Shortcut.formula L (labels k) (GMP.encode (family k))).sum +
        (q.eval (GMP.encode (family k))).2.length) := by
    rw [inner_run _ _ missed,out]
  have pos : 0 < 2*k := by omega
  have price := through (family k) (GMP.Compact.innerBody L q)
    (by unfold M; omega) (by simp [family,Star.active k (groups k) pos])
    (by simp [family,Star.retained]) (unchanged _ _ pos) inner
  rw [← GMP.Compact.erased] at price
  have events : ((GMP.Compact.algorithm L q).eval (GMP.encode (family k))).2 =
      extendedEvents L q k I := by
    rw [GMP.Compact.execution]
    exact still_open _ _ _ _ _ (compact_miss hk small) out
  have value := congrArg Prod.fst price
  have count := congrArg Prod.snd price
  dsimp only [Execution.erase] at value count
  rw [events] at count
  exact ⟨(Code.executes_iff ..).mpr (Prod.ext value events),count⟩

end Trace


section Answer

variable {Z X Y : Type} {P : Plant Z X Y} {k t p : ℕ}

theorem Journey.answer {s I : Pick k t p} {xs : List (Pick k t p)}
    (h : Journey P (graph k t p) k s I xs) (D : ℕ → Bool) (z : Fin p)
    (given : s = choose k t D z) : I = choose k t (fun _ => true) z := by
  induction h generalizing D with
  | @final s best _ _ =>
    subst s
    have done (g : ℕ) (hg : g < t) : D g = true := by
      cases e : D g with
      | true => rfl
      | false =>
        obtain ⟨ok,more,_⟩ := Star.finish (k:=k) D z hg e
        have := best.2 _ ok
        omega
    ext i
    obtain ⟨x,rfl⟩ := (label (k:=k) (t:=t) (p:=p)).surjective i
    rw [chosen,chosen]
    rcases (group_le x).eq_or_lt with eq | lt
    · simp [eq]
    rw [done _ lt]
  | @gain s v I xs _ _ win len _ _ ih =>
    subst s
    have fe := ((graph k t p).feasible_iff_independent v).mpr win.1.1
    have size := win.1.2
    rw [distance_card] at len
    obtain ⟨g,_,_,up,_⟩ := shortest D z fe (by omega) len.le
    exact ih (Function.update D g true) up

/-- The scan in decreasing order and the actual output take different
    padding labels. Both have maximum cardinality. -/
def finished (k : ℕ) (hk : 2 ≤ k) (rev : Bool) : Selection (labels k) :=
  choose k (groups k) (fun _ => true) (endpad (show 0 < 2*k by omega) rev)

theorem two_masks (hk : 2 ≤ k) :
    let x := GMP.encode (family k)
    (Screen.front.eval x).1 = ((x,GMP.mask (finished k hk true)),false) ∧
    (family k).Maximum (finished k hk true) ∧
    finished k hk true ≠ finished k hk false := by
  have history := passes (groups k) (show 0 < k by omega) (show 3 ≤ 2*k by omega)
  refine ⟨history.1,history.2.1,?_⟩
  intro eq
  have same := congrArg (fun J : Pick k (groups k) (2*k) => row J (groups k)) eq
  simp [finished,pad_row,endpad] at same
  omega

end Answer


section Result

open Execution

def observedRate := Amort.coefficient+1500000

def dispatch (x : GMP.Input) := (Screen.front.eval x).2 ++ [.assign,.guard]

/-- The one witness xs describes both the terminal calls and the
    charge in the very same execution that returns the final mask. -/
structure Executed (a : Shelf.Programs) (q : GraphicCode) (w : ℕ)
    {k : ℕ} (hk : 2 ≤ k) (xs : List (Selection (labels k))) : Prop where
  sizes : Sizes k
  path : History installed a hk (finished k hk false) xs
  optimal : (family k).Maximum (finished k hk false)
  requested : (xs.length+1)*(vertices k/2) = k*vertices k
  elapsed : ((xs ++ [finished k hk false]).map (reached installed (family k))).sum =
    vertices k-(k+1)
  search_cost : (charge installed (family k) xs (finished k hk false) : ℝ) ≤
    tariff observedRate * allowanceForLong k
  base : erase (q.base.eval (GMP.encode (family k))) =
    (GMP.mask (finished k hk false),totalFee installed a hk (finished k hk false) xs)
  trace : let x := GMP.encode (family k)
          (Screen.compile q).Executes x
            (GMP.mask (finished k hk false),dispatch x ++ (q.eval x).2)
  expansion : let x := GMP.encode (family k)
              let b := totalFee installed a hk (finished k hk false) xs
              b ≤ (q.eval x).2.length ∧ (q.eval x).2.length ≤ w*b
  extra : ∀ L < labels k,
    let x := GMP.encode (family k)
    let es := extendedEvents L q k (finished k hk false)
    (GMP.Compact.algorithm L q).Executes x (GMP.mask (finished k hk false),es) ∧
    es.length = overhead (vertices k) (labels k) (k*(2*k+1)) +
      ((Shortcut.formula L (labels k) x).sum + (q.eval x).2.length)

/-- One installed backend, code tree and scalar expansion width
    before all choices of k. -/
theorem complete :
    ∃ (a : Shelf.Programs) (q : GraphicCode) (w : ℕ), 0 < w ∧
      GMP.Solves (Capped.solver (Shelf.backend a installed.methods)) ∧
      FourStars.Uniform q ∧
      (∀ x, erase (q.base.eval x) =
        (Capped.solver (Shelf.backend a installed.methods)).run x) ∧
      ∀ (k : ℕ) (hk : 2 ≤ k), ∃ xs, Executed a q w hk xs := by
  obtain ⟨a,_,_,pos,ok⟩ := Shelf.assemble Records.short_program Press.two_name_program
    Third.three_name_program Sunrise.plain_program Sunrise.packed_program
  have law := Shelf.implementation Search.U1.nonneg pos Search.U1.correct ok
  have solved := Capped.solves law
  obtain ⟨q,uniform,same⟩ := FourStars.realize solved
  obtain ⟨w,positive,scalar⟩ := q.scalar_spec
  refine ⟨a,q,w,positive,solved,uniform,same,?_⟩
  intro k hk
  obtain ⟨I,xs,path⟩ := observed hk law (installed_work hk)
  have eq : I = finished k hk false :=
    path.long.answer (fun _ => false) (endpad (show 0 < 2*k by omega) false) rfl
  subst I
  let x := GMP.encode (family k)
  have base := (same x).trans path.original
  obtain ⟨out,lo,hi⟩ := scalar x
  have value := congrArg Prod.fst base
  have b := congrArg Prod.snd base
  dsimp only [erase] at value b
  have ans : (q.eval x).1 = GMP.mask (finished k hk false) := out.trans value
  rw [b] at lo hi
  refine ⟨xs,sizes hk,path,path.long.optimal,?_,path.rounds.2.1,?_,base,?_,⟨lo,hi⟩,?_⟩
  · rw [path.length,(sizes hk).requested]
  · have fee := path.long.work (installed_work hk) (small hk)
    rw [path.length,expand hk] at fee
    exact fee
  · change (Screen.compile q).Executes x (GMP.mask (finished k hk false),dispatch x ++ (q.eval x).2)
    have start : (Screen.front.eval x).1 = ((x,GMP.mask (finished k hk true)),false) :=
      (two_masks hk).1
    rw [Code.executes_iff,Screen.execution]
    simp only [start,Bool.false_eq_true,ite_false,ans,dispatch,List.append_assoc,
      List.cons_append,List.nil_append]
  · intro L short
    have run := extended hk (q:=q) (I:=finished k hk false) ans L short
    rw [path.maximum] at run
    exact run

end Result



/-! A lower bound for this implementation. Chart preprocessing feeds a
    fixed rake-and-compress pipeline. Even counting just two loop-control
    operations per inner iteration forces a logarithmic factor. -/

section Raking

open GMP.Cluster

private theorem loop_floor {α : Type} {p : ℕ → α → Cost.Run α} {c : ℕ}
    (step : ∀ i a, c ≤ (p i a).2 + 2) (k : ℕ) (a : α) :
    c*k ≤ (Cost.loop k p a).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Cost.loop_succ]
    have := step k (Cost.loop k p a).1
    dsimp only
    omega

private theorem scans (a : Rake.State) (n t : ℕ) :
    2*n*t ≤ (Rake.run n t a).2 := by
  unfold Rake.run
  apply loop_floor (c:=2*n)
  intro i v
  have h : 2*n ≤ (Rake.pass n v).2 :=
    loop_floor (p:=Rake.step n v.1.1) (fun _ _ => Nat.le_add_left _ _) _ _
  exact h.trans (Nat.le_add_right _ _)

def minimum (n : ℕ) := 32*n*Time.width n

private theorem rake_floor (d : Comb.Data) :
    minimum d.1 ≤ (Rake.create d).2 := by
  have run := scans (Rake.allocate d).1 (2*d.1+1) (Rake.rounds d.1)
  have fee : minimum d.1 ≤ 2*(2*d.1+1)*Rake.rounds d.1 := by
    unfold minimum Rake.rounds
    nlinarith
  simp only [Rake.create,Rake.pipeline,Cost.bind,(Rake.dimensions_spec d.1).1]
  exact (fee.trans run).trans (by omega)

private theorem rakes (x : Cluster.Input) : minimum x.1 ≤ (Rake.build x).2 := by
  have size : (Comb.setup x).1.1 = x.1 := rfl
  have price := rake_floor (Comb.setup x).1
  rw [size] at price
  rw [Rake.build,Cost.bind_cost]
  exact price.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

private theorem paid_first {A B : Type} {u : Cost.Run A} {f : A → Cost.Run B}
    {b : ℕ} (h : b ≤ u.2) : b ≤ (Cost.bind u f).2 :=
  h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem grid (x : Cluster.Input) :
    minimum x.1 ≤ (Cluster.setup x).2 := by
  unfold Cluster.setup Cluster.pipeline
  exact paid_first (rakes x)

theorem prepared (q : Change.Core) :
    minimum q.sizes.1 ≤ (Forge.mesh q).2 := by
  unfold Forge.mesh
  apply paid_first
  exact grid (q.sizes.1,q.data.rows)

theorem initialized {X : Type} (lib : Desk.Library X) (z : Change.Boot) :
    minimum z.2.2.sizes.1 ≤ (Forge.seed lib z).2 := by
  have init : minimum z.2.2.sizes.1 ≤ (Forge.setup lib z.2.2).2 := by
    unfold Forge.setup Forge.context
    exact paid_first (paid_first (prepared z.2.2))
  unfold Forge.seed
  apply paid_first
  exact init

end Raking


section Repeated

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)}
  {s I : Selection m} {xs : List (Selection m)}

theorem initialization (hs : Independent G.matrix s) :
    minimum n ≤ (installed.init (board G s)).2 := by
  let z := Change.boot (board G s)
  have header := (Change.boot_spec hs).2.2.1.header
  have size : z.1.2.2.sizes.1 = n := congrArg (fun u => u.1.1) header
  have cost := initialized Desk.localLibrary z.1
  rw [size] at cost
  change minimum n ≤ z.2+(Forge.seed Desk.localLibrary z.1).2+1
  omega

theorem minimum_charge (hs : Independent G.matrix s) :
    minimum n ≤ receipt installed G s := by
  have base := initialization hs
  unfold receipt
  dsimp only
  omega

theorem Journey.floor (h : Journey installed G k s I xs) :
    (xs.length+1)*minimum n ≤ charge installed G xs I := by
  induction h with
  | @final s best _ _ =>
    have h := minimum_charge ((G.feasible_iff_independent s).mp best.1)
    simpa [charge] using h
  | @gain s v I xs low _ _ _ _ _ ih =>
    have now := minimum_charge low.feasible
    simp only [charge,List.cons_append,List.map_cons,List.sum_cons,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

end Repeated


/-! Matching upper and lower bounds for the *same* scalar execution.
    The lower bound uses only work done by this particular algorithm. -/

section Tightness

open Execution

variable {a : Shelf.Programs} {q : GraphicCode} {k w : ℕ} {hk : 2 ≤ k}
  {xs : List (Selection (labels k))}

theorem Executed.lower (h : Executed a q w hk xs) :
    9 * Time.target (vertices k) (labels k) ≤
      (charge installed (family k) xs (finished k hk false) : ℝ) := by
  have preprocessing := h.path.long.floor
  rw [h.path.length,show groups k+1 = 2*k by unfold groups; omega] at preprocessing
  refine le_trans ?_ (Nat.cast_le.mpr preprocessing)
  change _ ≤ (↑(2*k*minimum (vertices k) : ℕ) : ℝ)
  simp only [minimum,Nat.cast_mul,Nat.cast_ofNat]
  have w := target_estimate hk
  have positive := Time.target_nonneg (small hk).npos (labels k)
  unfold Time.W at w
  linarith only [w,positive]

theorem Executed.suffix (h : Executed a q w hk xs) :
    charge installed (family k) xs (finished k hk false) ≤
      (q.eval (GMP.encode (family k))).2.length := by
  apply le_trans _ h.expansion.1
  unfold totalFee reducedFee
  omega

theorem Executed.paid (h : Executed a q w hk xs) :
    charge installed (family k) xs (finished k hk false) ≤
      ((Screen.compile q).eval (GMP.encode (family k))).2.length := by
  have result := (Code.executes_iff ..).mp h.trace
  rw [result]
  simp only [List.length_append]
  exact h.suffix.trans (Nat.le_add_left _ _)

theorem Executed.extra_paid (h : Executed a q w hk xs)
    (L : ℕ) (small : L < labels k) :
    charge installed (family k) xs (finished k hk false) ≤
      ((GMP.Compact.algorithm L q).eval (GMP.encode (family k))).2.length := by
  have ev := h.extra L small
  have result := (Code.executes_iff ..).mp ev.1
  rw [result]
  change _ ≤ (extendedEvents _ _ _ _).length
  rw [ev.2]
  exact h.suffix.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

/-- The closed implementation attains the U3 order on this family.
    Only the late searches are needed for the lower bound, and the
    upper bound applies to the whole run, including simplification.
    The same code works on arbitrary inputs. -/
theorem tight :
    ∃ (a : Shelf.Programs) (q : GraphicCode) (w : ℕ) (C : ℝ), 0 < w ∧ 0 ≤ C ∧
      GMP.Solves (Capped.solver (Shelf.backend a installed.methods)) ∧
      (∀ n m (G : Instance (Fin n) (Fin m)),
        ∃! z, (Screen.compile q).Executes (GMP.encode G) z ∧ Meets C G (erase z)) ∧
      (∀ x, erase (q.base.eval x) =
        (Capped.solver (Shelf.backend a installed.methods)).run x) ∧
      ∀ (k : ℕ) (hk : 2 ≤ k), ∃ xs, Executed a q w hk xs ∧
        let target := Time.target (vertices k) (labels k)
        let d := charge installed (family k) xs (finished k hk false)
        let len := ((Screen.compile q).eval (GMP.encode (family k))).2.length
        9 * target ≤ (d : ℝ) ∧ d ≤ len ∧ (len : ℝ) ≤ C * target := by
  obtain ⟨a,q,w,p,solved,universal,eq,all⟩ := complete
  obtain ⟨C,nn,ok⟩ := universal
  refine ⟨a,q,w,C,p,nn,solved,ok,eq,?_⟩
  intro k hk
  obtain ⟨xs,run⟩ := all k hk
  refine ⟨xs,run,run.lower,run.paid,?_⟩
  obtain ⟨z,⟨result,meet⟩,_⟩ := ok (vertices k) (labels k) (family k)
  have bill := meet.2.2
  rw [← (Code.executes_iff ..).mp result,allowance_pos (small hk).npos] at bill
  exact bill

end Tightness

#print axioms tight
#print axioms overcharge

end GMP.LongRun

