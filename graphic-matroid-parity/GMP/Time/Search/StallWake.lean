import GMP.Time.Search.StallEarly

/-!
# Global high and low activations as read on each physical row
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

structure Marks where
  H : ℕ → Prop
  L : ℕ → Prop

def Marks.get (C : Marks) (u : Bool) := if u then C.H else C.L
def Marks.lit (C : Marks) (v : Bool) (t : Ticket) :=
  key t ≠ 0 ∧ C.get (role v t) (key t)

def up (v : Bool) (C : Marks) (t : Ticket) := role v t = true ∧ C.lit v t
def down (v : Bool) (C : Marks) (t : Ticket) := role v t = false ∧ C.lit v t

def Seen (n g : ℕ) (v : Bool) (C : Marks) (L : List Ticket) (t : Ticket) :=
  ∃ s ∈ lane n L g, down v C s ∧ directs v t s

structure Settle (k n g : ℕ) (v : Bool) (C : Marks) (L : List Ticket) (q : Card) : Prop
    extends Code k n g v L q where
  rises : ∀ ⦃i t⦄, Spot n L g i t → (q.b.high i ↔ up v C t)
  falls : ∀ ⦃i t⦄, Spot n L g i t → (q.b.low i ↔ down v C t)
  free : ∀ ⦃i t⦄, Spot n L g i t → q.free i → target v t
  ready : ∀ ⦃i t⦄, Spot n L g i t → target v t → q.free i ∨ Seen n g v C L t

def Known (k n : ℕ) (v : Bool) (C : Marks) (L : List Ticket) (Q : ℕ → Card) :=
  ∀ g, Settle k n g v C L (Q g)

structure Admit (n : ℕ) (v : Bool) (C : Marks) (d : ℕ) (L : List Ticket) (t : Ticket) : Prop where
  older : down v C t → old t
  early : up v C t → ∀ ⦃s⦄, s ∈ L → row n t = row n s → down v C s → directs v t s → level s < level t →
    d < level t + level s

open scoped Classical in
noncomputable def choice (v : Bool) (C : Marks) (t : Ticket) : Mode :=
  if target v t then .target else if C.lit v t then .lamp (role v t) else .off

variable {C C' : Marks}

theorem up_eq (w : role v t = true) : up v C t ↔ key t ≠ 0 ∧ C.H (key t) := by
  simp [up,Marks.lit,Marks.get,w]

theorem down_eq (w : role v t = false) : down v C t ↔ key t ≠ 0 ∧ C.L (key t) := by
  simp [down,Marks.lit,Marks.get,w]

theorem Seen.append (w : Seen n g v C L t) (R : List Ticket) :
    Seen n g v C (L++R) t := by
  obtain ⟨s,m,h⟩ := w
  exact ⟨s,(lane_prefix n g ⟨_,rfl⟩).mem m,h⟩

theorem Settle.off (w : Settle k n g v C L q) (e : Spot n L g i t) (r : ¬C.lit v t) :
    ¬Orbit.liveSlot q.b i :=
  fun h => r (h.elim (fun f => ((w.rises e).mp f).2) (fun f => ((w.falls e).mp f).2))

theorem blank_settle (k n g : ℕ) (v : Bool) (C : Marks) :
    Settle k n g v C [] (blank k v) := by
  have w : ∀ ⦃i t⦄, Spot n [] g i t → False := by simp [Spot,lane]
  exact ⟨⟨rfl,rfl,rfl,fun _ _ e => (w e).elim,fun _ _ e => (w e).elim,fun _ p => p.elim,
    fun _ p => p.elim⟩,fun _ _ e => (w e).elim,fun _ _ e => (w e).elim,
      fun _ _ e => (w e).elim,fun _ _ e => (w e).elim⟩

end GMP.Search.Stall

/-!
# The three scalar installation codes and lamp safety
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

noncomputable def installed (q : Card) (v : Bool) (C : Marks) (t : Ticket) :=
  q.file (name t) (sample t) (choice v C t)

theorem choice_up : choice v C t = .lamp true ↔ up v C t := by
  unfold choice up
  split
  · rename_i h
    exact iff_of_false (by simp) (fun e => e.2.1 h.1)
  split <;> simp_all

theorem choice_down : choice v C t = .lamp false ↔ down v C t := by
  unfold choice down
  split
  · rename_i h
    exact iff_of_false (by simp) (fun e => e.2.1 h.1)
  split <;> simp_all

theorem choice_target : choice v C t = .target ↔ target v t := by
  unfold choice
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (by split <;> simp) (by assumption)

theorem Settle.install (z : Settle k n g v C L q) (o : Order b m k n (L++[t]))
    (j : k ≤ 2^x) (e : g = row n t) (w : Admit n v C d L t) :
    Harbor.Entry q m d x (Guild.name t) (sample t) (choice v C t) := by
  have mem : t ∈ L++[t] := List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨z.size.symm ▸ j,?_,?_,o.low mem,?_⟩
  · have h := o.tight mem
    rw [lane_add,List.length_append,List.length_singleton] at h
    rwa [z.size,z.used,e]
  · rw [z.size]
    exact o.allowed mem
  cases p : choice v C t with
  | off => trivial
  | target => exact Nat.lt_succ_self _
  | lamp a =>
    cases a
    · have b := choice_down.mp p
      exact inherited z.toCode o e (w.older b) b.2.1 b.1
    have b := choice_up.mp p
    exact Stall.high z.toCode o e b.2.1 b.1
      (fun _ _ m f => w.early b m.mem.1 (e.symm.trans m.mem.2.symm) ((z.falls m).mp f))

theorem Code.install (z : Code k n g v L q) (e : g = row n t) (C : Marks) :
    Code k n g v (L++[t]) (installed q v C t) := by
  unfold installed Card.file
  cases p : choice v C t with
  | off => exact z.append e
  | target =>
    have y := z.append e
    exact ⟨y.size,y.used,y.side,y.entry,y.name,y.high,y.low⟩
  | lamp a =>
    cases a
    · have b := choice_down.mp p
      exact (z.append e).turn (z.site e) b.2.1 b.1
    have b := choice_up.mp p
    exact (z.append e).turn (z.site e) b.2.1 b.1

end GMP.Search.Stall

/-!
# The records on all previously installed slots are retained
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

theorem rises_install (q : Card) (v : Bool) (C : Marks) (t : Ticket) (i : ℕ) :
    (installed q v C t).b.high i ↔ q.b.high i ∨ i = q.b.n ∧ up v C t := by
  rw [← choice_up]
  unfold installed Card.file
  cases choice v C t with
  | lamp a => cases a <;> simp [Mode.result,Card.openAt,Card.atGraph,alter,Card.more,Mini.openR]
  | _ => simp [Mode.result,Card.track,Card.more]

theorem falls_install (q : Card) (v : Bool) (C : Marks) (t : Ticket) (i : ℕ) :
    (installed q v C t).b.low i ↔ q.b.low i ∨ i = q.b.n ∧ down v C t := by
  rw [← choice_down]
  unfold installed Card.file
  cases choice v C t with
  | lamp a => cases a <;> simp [Mode.result,Card.openAt,Card.atGraph,alter,Card.more,Mini.openR]
  | _ => simp [Mode.result,Card.track,Card.more]

theorem free_install (q : Card) (v : Bool) (C : Marks) (t : Ticket) (i : ℕ) :
    (installed q v C t).free i ↔ q.free i ∨ i = q.b.n ∧ target v t := by
  rw [← choice_target]
  unfold installed Card.file
  cases choice v C t <;>
    simp [Mode.result,Card.openAt,Card.atGraph,Card.track,Card.more,Mini.openR]

theorem Settle.append (z : Settle k n g v C L q) (e : g = row n t)
    (outside : ¬q.free q.b.n) :
    Settle k n g v C (L++[t]) (installed q v C t) := by
  refine ⟨z.toCode.install e C,?_,?_,?_,?_⟩
  · intro i s m
    rw [rises_install]
    rcases z.cases e m with h|⟨rfl,rfl⟩
    · simp [z.rises h,(z.lt h).ne]
    have w : ¬q.b.high q.b.n := fun p => z.toCode.off s (.inl p)
    simp [w]
  · intro i s m
    rw [falls_install]
    rcases z.cases e m with h|⟨rfl,rfl⟩
    · simp [z.falls h,(z.lt h).ne]
    have w : ¬q.b.low q.b.n := fun p => z.toCode.off s (.inr p)
    simp [w]
  · intro i s m p
    rw [free_install] at p
    rcases z.cases e m with h|⟨rfl,rfl⟩
    · exact z.free h (p.resolve_right (fun f => (z.lt h).ne f.1))
    exact (p.resolve_left outside).2
  intro i s m p
  rw [free_install]
  rcases z.cases e m with h|⟨rfl,rfl⟩
  · exact (z.ready h p).imp Or.inl (fun a => a.append _)
  exact .inl (.inr ⟨rfl,p⟩)

end GMP.Search.Stall

/-!
# Transferring certificates through untouched rows and reservation passes
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

theorem Code.same (w : Code k n g v L q) (e : q'.b = q.b) (h : q'.name = q.name) :
    Code k n g v L q' := by
  refine ⟨e ▸ w.size,e ▸ w.used,e ▸ w.side,?_,?_,?_,?_⟩
  · rw [e]; exact w.entry
  · rw [h]; exact w.name
  · rw [e]; exact w.high
  rw [e]; exact w.low

theorem Settle.same (w : Settle k n g v C L q) (e : q'.b = q.b)
    (h : q'.name = q.name) (f : q'.free = q.free) : Settle k n g v C L q' := by
  refine ⟨w.toCode.same e h,?_,?_,?_,?_⟩
  · rw [e]; exact w.rises
  · rw [e]; exact w.falls
  · rw [f]; exact w.free
  rw [f]; exact w.ready

theorem Settle.adjust (w : Settle k n g v C L q) (e : lane n R g = lane n L g) :
    Settle k n g v C R q := by
  constructor
  · constructor
    · exact w.size
    · rw [e]; exact w.used
    all_goals try unfold Spot; rw [e]
    · exact w.side
    · exact w.entry
    · exact w.name
    · exact w.high
    exact w.low
  all_goals unfold Spot; rw [e]
  · exact w.rises
  · exact w.falls
  · exact w.free
  unfold Seen
  rw [e]
  exact w.ready

theorem Known.install (w : Known k n v C L Q)
    (h : Q' = Function.update Q (row n t)
      ((installed (Q (row n t)) v C t).record a))
    (e : ¬(Q (row n t)).free (Q (row n t)).b.n) : Known k n v C (L++[t]) Q' := by
  intro g
  rw [h]
  by_cases l : g = row n t
  · subst g
    rw [Function.update_self]
    exact ((w _).append (t:=t) rfl e).same rfl rfl rfl
  rw [Function.update_of_ne l]
  exact (w _).adjust (lane_other _ l)

theorem Known.record (w : Known k n v C L Q) (h : Sweep.Same Q Q') :
    Known k n v C L Q' := by
  intro g
  obtain ⟨_,e⟩ := h g
  rw [e]
  exact (w _).same rfl rfl rfl

end GMP.Search.Stall

/-!
# One raw key turns on all of its copies, including in retired rows
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

def Marks.set (C : Marks) (w : Bool) (y : ℕ) : Marks :=
  if w then ⟨Mini.openR C.H y,C.L⟩ else ⟨C.H,Mini.openR C.L y⟩

def Copies (n : ℕ) (L : List Ticket) (v w : Bool) (y : ℕ) (l : List Pair) :=
  ∀ g i, (g,i) ∈ l ↔ ∃ t, Spot n L g i t ∧ role v t = w ∧ key t = y

theorem set_high (p : y ≠ 0) :
    up v (C.set w y) t ↔ up v C t ∨ w = true ∧ role v t = true ∧ key t = y := by
  cases w <;> cases h : role v t <;>
    simp [up,Marks.lit,Marks.get,h,Marks.set,Mini.openR]
  grind

theorem set_low (p : y ≠ 0) :
    down v (C.set w y) t ↔ down v C t ∨ w = false ∧ role v t = false ∧ key t = y := by
  cases w <;> cases h : role v t <;>
    simp [down,Marks.lit,Marks.get,h,Marks.set,Mini.openR]
  grind

theorem Seen.set (e : Seen n g v C L t) (p : y ≠ 0) (w : Bool) :
    Seen n g v (C.set w y) L t := by
  obtain ⟨s,m,d,h⟩ := e
  exact ⟨s,m,(set_low p).mpr (.inl d),h⟩

theorem Copies.iff (z : Copies n L v w y l) (e : Spot n L g i t) :
    (g,i) ∈ l ↔ role v t = w ∧ key t = y := by
  rw [z]
  constructor
  · rintro ⟨s,m,h⟩
    rwa [only e m]
  exact fun h => ⟨_,e,h⟩

theorem Settle.wake (z : Settle k n g v C L q) (a : Code k n g v L q') (p : y ≠ 0)
    (m : Copies n L v w y l)
    (h : ∀ i, q'.b.high i ↔ q.b.high i ∨ w = true ∧ (g,i) ∈ l)
    (d : ∀ i, q'.b.low i ↔ q.b.low i ∨ w = false ∧ (g,i) ∈ l)
    (f : ∀ i, q'.free i → q.free i)
    (r : ∀ i, q.free i → q'.free i ∨ ∃ j, w = false ∧ (g,j) ∈ l ∧ hits q.b j i) :
    Settle k n g v (C.set w y) L q' := by
  refine ⟨a,?_,?_,fun _ _ e s => z.free e (f _ s),?_⟩
  · intro i t e
    rw [h,z.rises e,m.iff e,set_high p]
    cases w <;> simp
  · intro i t e
    rw [d,z.falls e,m.iff e,set_low p]
    cases w <;> simp
  intro i t e b
  rcases z.ready e b with u|u
  · rcases r _ u with l|⟨j,rfl,v,c⟩
    · exact .inl l
    obtain ⟨s,j',v',h⟩ := (m _ _).mp v
    exact .inr ⟨s,List.mem_iff_getElem?.mpr ⟨j,j'⟩,(set_low p).mpr (.inr ⟨rfl,v',h⟩),
      (z.adjacent e j').mp ((Docket.backwards ..).mp c)⟩
  exact .inr (u.set p w)

end GMP.Search.Stall

/-!
# Reconciling physical activation traces with the keyed lamps
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

theorem Copies.located (z : Copies n L v w y l) (o : Order b m k n L)
    (p : y ≠ 0) (e : (g,i) ∈ l) : (g,j) ∈ l ↔ j = i := by
  refine ⟨fun u => ?_,fun h => h ▸ e⟩
  obtain ⟨s,m,_,r⟩ := (z _ _).mp e
  obtain ⟨t,h,_,b⟩ := (z _ _).mp u
  exact o.one h m (b ▸ p) (b.trans r.symm)

theorem Settle.quiet (z : Settle k n g v C L q) (p : y ≠ 0)
    (e : Copies n L v w y l) (f : Chime.Absent g l) :
    Settle k n g v (C.set w y) L q :=
  z.wake z.toCode p e (fun i => by simp [f i]) (fun i => by simp [f i])
    (fun _ => id) (fun _ => Or.inl)

theorem Known.high (z : Known k n v C L Q) (o : Order b m k n L) (p : y ≠ 0)
    (e : Copies n L v true y l) (u : Chime.Raise Q Q' l) (h : Chime.Fixed Q Q' l) :
    Known k n v (C.set true y) L Q' := by
  intro g
  by_cases m : Chime.Absent g l
  · rw [h _ m]
    exact (z _).quiet p e m
  unfold Chime.Absent at m
  push Not at m
  obtain ⟨i,b⟩ := m
  obtain ⟨t,r,s,d⟩ := (e _ _).mp b
  obtain ⟨a,B,w⟩ := u _ _ b
  rw [w]
  refine (z g).wake (((z g).turn r (d ▸ p) s).same rfl rfl) p e ?_ ?_
    (fun _ => id) (fun _ => Or.inl)
  · intro j
    rw [e.located o p b,and_iff_right rfl]
    rfl
  intro j
  simp only [Bool.true_eq_false,false_and,or_false]
  rfl

theorem Known.low (z : Known k n v C L Q) (o : Order b m k n L) (p : y ≠ 0)
    (e : Copies n L v false y l) (u : Chime.Lower Q Q' l) (h : Chime.Fixed Q Q' l) :
    Known k n v (C.set false y) L Q' := by
  intro g
  by_cases m : Chime.Absent g l
  · rw [h _ m]
    exact (z _).quiet p e m
  unfold Chime.Absent at m
  push Not at m
  obtain ⟨i,b⟩ := m
  obtain ⟨t,r,s,d⟩ := (e _ _).mp b
  obtain ⟨a,P,w,f⟩ := u _ _ b
  rw [w]
  refine (z g).wake (((z g).turn r (d ▸ p) s).same rfl rfl) p e ?_ ?_
    (fun j u => ((f j).mp u).1) ?_
  · intro j
    simp only [Bool.false_eq_true,false_and,or_false]
    rfl
  · intro j
    rw [e.located o p b,and_iff_right rfl]
    rfl
  intro j h
  by_cases x : hits (Q g).b i j
  · exact .inr ⟨i,rfl,b,x⟩
  exact .inl ((f j).mpr ⟨h,x⟩)

end GMP.Search.Stall

/-!
# Raw high and low release hypotheses pay for every local activation
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

def OnTime (n : ℕ) (v : Bool) (C : Marks) (d y : ℕ) (L : List Ticket) :=
  ∀ ⦃t s⦄, t ∈ L → s ∈ L → row n t = row n s → role v t = true → key t = y →
    down v C s → directs v t s → level s < level t → d ≤ level t + level s

def Future (n : ℕ) (v : Bool) (C : Marks) (d y : ℕ) (L : List Ticket) :=
  ∀ ⦃t s⦄, t ∈ L → s ∈ L → row n t = row n s → up v C t → role v s = false →
    key s = y → directs v t s → level s < level t → d < level t + level s

theorem Known.raise (z : Known k n v C L Q) (o : Order b m k n L)
    (e : Copies n L v true y l) (p : x < y) (u : ¬C.H y) (w : OnTime n v C d y L) :
    Chime.Request (n*n) d x y Q l := by
  intro g i h
  obtain ⟨t,r,s,c⟩ := (e _ _).mp h
  have a : ¬C.lit v t := fun f => u (by simpa [Marks.get,s,c] using f.2)
  have b := z g
  refine ⟨r.mem.2 ▸ o.bounds r.mem.1,?_,(b.index r).trans c⟩
  exact b.first o r (by omega) s (b.off r a) (by omega) fun _ _ m f =>
    w r.mem.1 m.mem.1 (r.mem.2.trans m.mem.2.symm) s c ((b.falls m).mp f)

def Last (C : Marks) (y : ℕ) := ∀ i, C.L i → i < y

theorem Known.lower (z : Known k n v C L Q) (o : Order b m k n L)
    (e : Copies n L v false y l) (p : y ≠ 0) (u : Last C y) (w : Future n v C d y L) :
    Chime.Start (n*n) d Q l := by
  intro g i h
  obtain ⟨t,r,s,c⟩ := (e _ _).mp h
  have a : ¬C.lit v t := by
    intro f
    exact lt_irrefl _ (u y (by simpa [Marks.get,s,c] using f.2))
  have b := z g
  refine ⟨r.mem.2 ▸ o.bounds r.mem.1,?_⟩
  apply b.later o r (c ▸ p) s (b.off r a)
  · left
    intro j f
    obtain ⟨t',m,_,l⟩ := b.toCode.low f
    rw [b.index m,b.index r,c]
    exact u _ ((down_eq l).mp ((b.falls m).mp f)).2
  intro j y m f
  exact w m.mem.1 r.mem.1 (m.mem.2.trans r.mem.2.symm) ((b.rises m).mp f) s c

end GMP.Search.Stall

