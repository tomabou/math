import GMP.Time.Search.GuardWindLoad

/-!
# Absence of a pending appointment at the end of a day
-/

namespace GMP.Search.Temporal

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

section EndDay

variable {α : Type*} {A : Contacts α} (w : Calendar.OK lib E B V)
include w

theorem lit (e : Mirror.crossing E B V.C i j) (le : i ≤ V.x) : V.C.H i := by
  obtain ⟨_,u,_,hu,_,_,_,rfl,_,h,_⟩ := e
  exact by_contra fun n => (w.light hu h n).1.not_ge le

theorem ended (done : V.quiet) (a : Mirror.physical E B V.C A)
    (first : A.First (Relay.get E.pitch i) (Relay.get E.pitch j))
    (e : Mirror.crossing E B V.C i j) (side : Relay.HighSide E.pitch i j)
    (today : Relay.day E.pitch i j = V.d) : i ≤ V.x := by
  by_contra! late
  obtain ⟨p,u⟩ := e
  have lit : V.C.H i := by
    obtain ⟨x,_,h,_,_,_,rfl,_,b,_⟩ := u
    exact w.lit done h b
  apply late.not_ge
  refine w.past done ?_ today
  rcases w.book.split u lit side with h|h
  · have clock : Relay.atTime V.d V.x ≤ Relay.due E.pitch i j := by
      rw [Relay.due,today]
      exact Relay.atTime_le.mpr (.inr ⟨rfl,late.le⟩)
    have all := (w.both.bank p).gate.system.advance clock fun τ need =>
      Relay.atTime_lt.mpr (.inl (today.trans_lt (w.ready done ⟨p,.inl need⟩)))
    exact ⟨p,.inl (all.1.state.first (w.book.ends _ _) w.book.pitch
      (fun _ _ y => a ⟨p,w.book.through y⟩) first h side le_rfl)⟩
  exact w.both.collected a first h today.le

theorem arrived (a : Mirror.physical E B V.C A)
    (first : A.First (Relay.get E.pitch i) (Relay.get E.pitch j))
    (e : Mirror.crossing E B V.C i j) (side : Relay.HighSide E.pitch i j)
    (today : Relay.day E.pitch i j = V.d) (le : i ≤ V.x) : V.sent i j := by
  refine w.both.firstSent a first e (lit w e le) side ?_
  exact Relay.atTime_le.mpr (.inr ⟨today,le⟩)

end EndDay

end GMP.Search.Temporal

/-!
# A correspondence between physical crossings and the current clock
-/

namespace GMP.Search.Temporal

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

structure Coverage (E : District.Config) (B : District.Book) (C : Stall.Marks)
    (A : Contacts ℕ) (k : ℕ) : Prop where
  physical : Mirror.physical E B C A
  width : ∀ ⦃x y⦄, Active A k x y → slot x < E.pitch ∧ slot y < E.pitch
  cross : ∀ ⦃x y⦄, Active A k x y →
    Mirror.crossing E B C (Relay.name E.pitch x) (Relay.name E.pitch y)

structure Day (lib : Desk.Library X) (E : District.Config) (B : District.Book)
    (V : Calendar.Clock X) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (k : ℕ) (t : Body n m) (f : Chart n m) (q : Change.Core) : Prop where
  hs : UMP.Independent G.matrix s
  ready : q.Ready G s t f
  grown : (machine G.matrix s).Grown (valid G.matrix s) k t
  clock : Calendar.OK lib E B V
  date : V.d = 2*k+1
  reports : Coverage E B V.C (links G s t f) k

theorem cursor {A : Contacts ℕ} (xv : Active A k x y) (wx : slot x < b) (r : ℕ) :
    x ≤ Relay.get b r ↔ Relay.name b x ≤ r := by
  by_cases h : r = 0
  · subst r
    have ht : level (Relay.get b 0) = 0 := by simp [Relay.height,Relay.get]
    have lt := xv.height.1
    have nz : 0 < Relay.name b x := Nat.succ_pos _
    exact iff_of_false (fun h => (show level (Relay.get b 0) < level x by omega).not_ge
      (level_mono h)) nz.not_ge
  have width : slot (Relay.get b r) < b := Nat.mod_lt _ (Nat.zero_lt_of_lt wx)
  rw [← Relay.name_le wx width,Relay.name_get b h]

namespace Day

variable (d : Day lib E B V G s k t f q)
include d

theorem first (act : Active (links G s t f) k x y) :
    ∃ a b, Active (links G s t f) k a b ∧ (links G s t f).First a b := by
  obtain ⟨⟨h,i,j⟩,hi⟩ := Grid.exists_first (join_law (law d.hs) k) d.grown (act.live d.ready)
  exact ⟨_,_,active_of_live (h:=h) (i:=i) (j:=j) d.ready hi.1,
    (d.ready.directory.physical.represents Names.injective).first d.grown hi⟩

theorem stamp (act : Active (links G s t f) k x y) :
    Relay.HighSide E.pitch (Relay.name E.pitch x) (Relay.name E.pitch y) ∧
    Relay.day E.pitch (Relay.name E.pitch x) (Relay.name E.pitch y) = V.d := by
  obtain ⟨wx,wy⟩ := d.reports.width act
  simp only [Relay.HighSide,Relay.day,Relay.height_name wx,Relay.height_name wy]
  exact ⟨act.side,act.day.trans d.date.symm⟩

theorem done (wind : Wind G s k t f E.pitch V.x D)
    (done : V.quiet) (empty : suffix D = []) : ∀ ⦃x y⦄, ¬ Active (links G s t f) k x y := by
  intro x y act
  obtain ⟨a,b,v,first⟩ := d.first act
  obtain ⟨wx,wy⟩ := d.reports.width v
  obtain ⟨h,today⟩ := d.stamp v
  apply (wind.clear empty v).not_ge
  rw [cursor v wx]
  exact ended d.clock done d.reports.physical
    (by rwa [Relay.get_name wx,Relay.get_name wy]) (d.reports.cross v) h today

end Day

end GMP.Search.Temporal

/-!
# No earlier external high turn can have been skipped
-/

namespace GMP.Search.Temporal

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

open Relay

theorem Coverage.same {C' : Stall.Marks} {A : Contacts ℕ}
    (r : Coverage E B C A k) (h : C'.L = C.L) : Coverage E B C' A k := by
  have eq : Mirror.crossing E B C' = Mirror.crossing E B C := by
    funext x y
    simp only [Mirror.crossing,District.Edge,h]
  exact ⟨fun _ _ t => r.physical (eq ▸ t),r.width,fun _ _ t => eq.symm ▸ r.cross t⟩

namespace Day

variable (d : Day lib E B V G s k t f q)
include d

theorem next (h : Calendar.Segment E V V' Q) (ok : Calendar.OK lib E B V') :
    Day lib E B V' G s k t f q :=
  ⟨d.hs,d.ready,d.grown,ok,h.day.trans d.date,d.reports.same h.low⟩

theorem letter (step : Calendar.Segment E V V' Q) (next : Calendar.OK lib E B V')
    (wind : Wind G s k t f E.pitch V.x D) (empty : suffix D = [])
    (act : Active (links G s t f) k x y) (le : x ≤ Relay.get E.pitch V'.x)
    {α : Type*} {R : Contacts α} (phys : Mirror.physical E B V'.C R) (h : R.First x y) :
    (Relay.name E.pitch x,Relay.name E.pitch y) ∈ Q := by
  obtain ⟨wx,wy⟩ := d.reports.width act
  obtain ⟨side,today⟩ := d.stamp act
  have late := lt_of_not_ge (mt (cursor act wx _).mpr (wind.clear empty act).not_ge)
  have sent := arrived next phys (by rwa [get_name wx,get_name wy])
    ((d.next step next).reports.cross act) side (today.trans step.day.symm)
    ((cursor act wx _).mp le)
  exact (step.letters _ _).mpr ⟨sent,today,late,(cursor act wx _).mp le⟩

theorem reached (step : Calendar.Segment E V V' Q) (next : Calendar.OK lib E B V')
    (wind : Wind G s k t f E.pitch V.x D) (empty : suffix D = [])
    (act : Active (links G s t f) k x y) : Relay.get E.pitch V'.x ≤ x := by
  obtain ⟨a,b,v,first⟩ := d.first act
  have early := Guards.before v (prior_of_first first v.order) act
  apply le_trans _ early
  by_contra! skip
  have m := d.letter step next wind empty v skip.le (d.next step next).reports.physical first
  have h := step.high _ _ m
  rw [← h,get_name (d.reports.width v).1] at skip
  exact lt_irrefl _ skip

end Day

end GMP.Search.Temporal

/-!
# Finding every minimum of the next high turn
-/

namespace GMP.Search.Temporal

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards

variable {X : Type} {lib : Desk.Library X} {E : District.Config} {B : District.Book}
  {V V' : Calendar.Clock X} {C : Stall.Marks}
  {k n m h i j r l b a c : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : Body n m} {f : Chart n m} {q : Change.Core}
  {x y z : Position} {Q : Street.Edges} {D : Tolls.Shelf JoinKey}

namespace Day

variable (d : Day lib E B V G s k t f q)
include d

theorem priority (act : Active (links G s t f) k x y)
    (low : ∀ ⦃a b⦄, Active (links G s t f) k a b → x ≤ a) :
    prior (links G s t f) (turn x y) := by
  obtain ⟨a,b,e,first⟩ := d.first act
  have le : turn x y ≤ turn a b := by
    rw [turn,turn,e.day,act.day]
    exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,low e⟩)
  exact fun _ _ hit early => (prior_of_first first e.order) hit (early.trans_le le)

theorem responses (step : Calendar.Segment E V V' Q) (next : Calendar.OK lib E B V')
    (wind : Wind G s k t f E.pitch V.x D) (empty : suffix D = []) :
    Responses (links G s t f) k E.pitch V'.x Q := by
  have reached := fun x y => d.reached (x:=x) (y:=y) step next wind empty
  refine ⟨fun _ _ e h => h.antisymm (reached _ _ e),?_⟩
  intro x y v eq first
  have earliest := d.priority v (fun _ _ w => eq.trans_le (reached _ _ w))
  have hit := v.first earliest first (fun _ _ => Physical.entry_symm)
  have phys : Mirror.physical E B V'.C (Windows.cut (links G s t f) y) :=
    (d.next step next).reports.physical
  have out := d.letter step next wind empty v eq.le phys hit
  exact ⟨_,out,Relay.ordinal_name (d.reports.width v).2⟩

theorem deliver (a : Calendar.Step lib E B V V' i Q c)
    (wind : Wind G s k t f E.pitch V.x D) (empty : suffix D = []) :
    ∃ Z j, Judges.high (Tree.capacity n m,((k,q),E.pitch,V'.x),Q) =
        ((((k,q),E.pitch,V'.x),Z),j) ∧
      Day lib E B V' G s k t f q ∧ Wind G s k t f E.pitch V'.x (Z,0) ∧
      c+j+Calendar.funds lib E B V'+upperPay G s k t (Z,0)+84000 ≤
        Calendar.funds lib E B V+upperPay G s k t D := by
  obtain ⟨Z,j,h,ready,time⟩ := Wind.load d.hs d.ready (d.responses a.covered a.ok wind empty)
  refine ⟨_,_,h,d.next a.covered a.ok,ready,?_⟩
  have b := a.paid
  rw [empty_upper empty G s k t]
  omega

end Day

end GMP.Search.Temporal

/-!
# Bounded repeat-until driven by a decreasing nonnegative rank
-/

namespace GMP.Search.Cycle

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change Schedule Position Windows Motions Judges Tolls Guards

variable {X Y : Type}

abbrev Check (X : Type) := X → Run ℕ
abbrev Step (X : Type) := X → Run (X × Bool)

def body (step : Step X) (z : ℕ × X) : Run ((ℕ × X) × Bool) :=
  Cost.bind (Cost.frame step z) fun y => ret ((y.1,y.2.1),y.2.2)

def loop (step : Step X) (z : ℕ × X) :=
  Cost.repeatUntil z.1 (fun _ => body step) z

def run (check : Check X) (step : Step X) (z : X) : Run X :=
  Cost.bind (check z) fun n =>
  Cost.bind (loop step (n,z)) fun y => ret y.2

theorem body_checked {step : Step X} (s : Checked Bit step) :
    Checked Bit (body step) := by certify_cost [s]

theorem loop_checked {step : Step X} (s : Checked Bit step) :
    Checked Bit (loop step) := by certify_cost [body_checked s]

theorem checked {check : Check X} {step : Step X} (c : Expr Bit check) (s : Checked Bit step) :
    Checked Bit (run check step) := by certify_cost [c,loop_checked s]

structure Round (step : Step X) (encode : Y → X) (rank funds : Y → ℕ)
    (valid done : Y → Prop) (limit : ℕ) : Prop where
  next : ∀ t, valid t →
    (∃ u c, step (encode t) = ((encode u,true),c) ∧ valid u ∧ done u ∧
      c + 3 + funds u ≤ limit + funds t) ∨
    (∃ u c, step (encode t) = ((encode u,false),c) ∧ valid u ∧
      rank u < rank t ∧ c + 4 + funds u ≤ funds t)

variable {step : Step X} {check : Check X} {encode : Y → X} {rank funds : Y → ℕ}
  {valid done : Y → Prop} {limit bound : ℕ} (r : Round step encode rank funds valid done limit)

include r

theorem Round.go (n i z : ℕ) (t : Y) (ok : valid t) (h : rank t < n) :
    ∃ u c, Cost.untilFrom (fun _ => body step) n i (z,encode t) = ((z,encode u),c) ∧
      valid u ∧ done u ∧ c + funds u ≤ limit + funds t := by
  induction n generalizing i t with
  | zero => omega
  | succ n ih =>
    rcases r.next t ok with ⟨u,c,e,v,d,b⟩|⟨u,c,e,v,d,b⟩
    · refine ⟨u,c+1+2,?_,v,d,by omega⟩
      simp only [Cost.untilFrom,body,Cost.bind,Cost.frame,e,ret,ite_true]
    obtain ⟨a,i',w,x,y,m⟩ := ih (i+1) u v (by omega)
    refine ⟨a,c+1+3+i',?_,x,y,by omega⟩
    rw [Cost.untilFrom]
    have o : body step (z,encode t) = (((z,encode u),false),c+1) := by
      simp only [body,Cost.bind,Cost.frame,e,ret]
    simp only [o,w,Bool.false_eq_true,ite_false]

theorem Round.finish (t : Y) (ok : valid t)
    (s : rank t < (check (encode t)).1) (p : (check (encode t)).2 ≤ bound) :
    ∃ u c, run check step (encode t) = (encode u,c) ∧
      valid u ∧ done u ∧ c + funds u ≤ bound + limit + 2 + funds t := by
  obtain ⟨u,c,e,a,b,h⟩ := r.go _ 0 (check (encode t)).1 t ok s
  refine ⟨u,(check (encode t)).2+(c+1)+1,?_,a,b,by omega⟩
  simp only [run,Cost.bind,loop,Cost.repeatUntil,e,ret]

end GMP.Search.Cycle

