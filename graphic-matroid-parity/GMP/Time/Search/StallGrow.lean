import GMP.Time.Search.StallWake

/-!
# Raw Join and Grow witnesses in the physical local archive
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

def Arc (n : ℕ) (v : Bool) (L : List Ticket) (s t : Ticket) :=
  s ∈ L ∧ t ∈ L ∧ row n s = row n t ∧ directs v s t

def Join (n : ℕ) (v : Bool) (C : Marks) (L : List Ticket) (x y : ℕ) :=
  ∃ s t, Arc n v L s t ∧ up v C s ∧ down v C t ∧ key s = x ∧ key t = y ∧
    level t < level s

def Grow (n : ℕ) (v : Bool) (L : List Ticket) (y a : ℕ) :=
  ∃ s t, Arc n v L s t ∧ target v s ∧ role v t = false ∧ key t = y ∧ name s = a

def AtOrder (b x y : ℕ) := toLex (Relay.day b x y,toLex (x,y))
def Collected (b : ℕ) (J : Mini.Rel) (x y : ℕ) :=
  Cert.Reaches (fun i j => J i j ∧ AtOrder b i j ≤ AtOrder b x y) x y

theorem Arc.of_slots (e : Spot n L g i s) (p : Spot n L g j t)
    (h : directs v s t) : Arc n v L s t :=
  ⟨e.mem.1,p.mem.1,e.mem.2.trans p.mem.2.symm,h⟩

theorem Arc.slots (w : Arc n v L s t) :
    ∃ g i j, Spot n L g i s ∧ Spot n L g j t := by
  obtain ⟨m,d,e,_⟩ := w
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp (in_lane.mpr ⟨m,rfl⟩ : s ∈ lane n L (row n s))
  obtain ⟨j,p⟩ := List.mem_iff_getElem?.mp (in_lane.mpr ⟨d,e.symm⟩)
  exact ⟨_,i,j,h,p⟩

theorem Settle.date (z : Settle k n g v C L q) (o : Order b m k n L)
    (p : q.b.edges i j) : q.b.date i j = Relay.day b (q.b.index i) (q.b.index j) := by
  change q.b.height i + q.b.height j = _
  rw [z.levelled o (q.b.in_range p).1,z.levelled o (q.b.in_range p).2]
  rfl

theorem Known.says (z : Known k n v C L Q) (o : Order b m k n L)
    (p : Hall.Edge (n*n) Q d x y) : Join n v C L x y ∧ Relay.day b x y = d := by
  obtain ⟨g,_,i,j,a,rfl,rfl,rfl⟩ := p
  have u := z g
  obtain ⟨s,e,_⟩ := u.toCode.high a.1
  obtain ⟨t,f,_⟩ := u.toCode.low a.2.1
  obtain ⟨p,r⟩ := ((u.edges e f).mp a).2.2
  exact ⟨⟨s,t,Arc.of_slots e f p,(u.rises e).mp a.1,(u.falls f).mp a.2.1,
    (u.index e).symm,(u.index f).symm,r⟩,(u.date o a).symm⟩

end GMP.Search.Stall

/-!
# A raw-key spanning certificate for every ordered prefix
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

def Gap (b n : ℕ) (v : Bool) (C : Marks) (L : List Ticket) (d f : ℕ) :=
  ∀ ⦃x y⦄, Join n v C L x y → d < Relay.day b x y → f ≤ Relay.day b x y

theorem Known.gap (z : Known k n v C L Q) (o : Order b m k n L) (h : Gap b n v C L d f) :
    Sweep.Gap (n*n) d f Q := by
  intro g a i j p s
  have u := (z.says o (x:=(Q g).b.index i) (y:=(Q g).b.index j)
    (d:=(Q g).b.date i j) ⟨g,a,i,j,p,rfl,rfl,rfl⟩)
  rw [← u.2] at s ⊢
  exact h u.1 s

theorem Settle.limit (z : Settle k n g v C L q) (o : Order b m k n L)
    (p : q.b.edges i j) : Cert.limit q.b i j = AtOrder b (q.b.index i) (q.b.index j) := by
  rw [Cert.limit,z.date o p]
  rfl

theorem Settle.collect (z : Settle k n g v C L q) (o : Order b m k n L)
    (p : q.b.edges i j) (r : Stable q d x M) (h : q.b.date i j ≤ d) :
    Collected b M (q.b.index i) (q.b.index j) := by
  intro E e f
  let R := fun i j => E (q.b.index i) (q.b.index j)
  have t : Equivalence R :=
    ⟨fun _ => e.refl _,fun a => e.symm a,fun a b => e.trans a b⟩
  apply r.1.prefixCert p h R t
  intro r s y
  have a := y.2
  rw [z.limit o y.1.1,z.limit o p] at a
  exact f _ _ ⟨y.1.2,a⟩

theorem Known.collect (z : Known k n v C L Q) (o : Order b m k n L)
    (u : Sweep.Calm (n*n) d r Q M) (e : Join n v C L x y)
    (h : Relay.day b x y ≤ d) : Collected b M x y := by
  obtain ⟨s,t,a,k,w,rfl,rfl,f⟩ := e
  obtain ⟨g,i,j,p,q⟩ := a.slots
  have c := z g
  have r := (c.edges p q).mpr ⟨(c.rises p).mpr k,(c.falls q).mpr w,a.2.2.2,f⟩
  rw [← c.index p,← c.index q] at h ⊢
  rw [← c.date o r] at h
  exact c.collect o r (u g (p.mem.2 ▸ o.bounds p.mem.1)) h

end GMP.Search.Stall

/-!
# Exact physical output on the first local Grow contact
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

theorem Known.output (z : Known k n v C L Q) (w : Copies n L v false y l)
    (e : Chime.Output Q l x) : Grow n v L y x := by
  obtain ⟨g,i,p,j,t,f,rfl⟩ := e
  obtain ⟨s,h,a,k⟩ := (w _ _).mp p
  have u := z g
  have v := (Docket.backwards ..).mp t
  have n : j < (Q g).b.n := by
    unfold directedAt Mini.flipR at v
    split at v
    · exact v.2.1
    exact v.1
  obtain ⟨r,b⟩ := u.slot n
  exact ⟨_,_,Arc.of_slots b h ((u.adjacent b h).mp v),u.free b f,a,k,(u.name b).symm⟩

theorem Known.earliest (z : Known k n v C L Q) (w : Copies n L v false y l)
    (e : Grow n v L y x) (h : Last C y)
    (r : ∀ j < y, C.L j → ¬Grow n v L j x) : Chime.Output Q l x := by
  obtain ⟨s,t,u,b,c,d,rfl⟩ := e
  obtain ⟨g,i,j,p,q⟩ := u.slots
  have m := z g
  refine ⟨g,j,(w g j).mpr ⟨_,q,c,d⟩,i,(Docket.backwards ..).mpr
    ((m.adjacent p q).mpr u.2.2.2),?_,m.name p⟩
  rcases m.ready p b with k|⟨s',v',a,f⟩
  · exact k
  obtain ⟨i',g'⟩ := List.mem_iff_getElem?.mp v'
  have y := ((down_eq a.1).mp a).2
  exact (r _ (h _ y) y ⟨_,_,Arc.of_slots p (i:=i) (j:=i') g' f,b,a.1,rfl,rfl⟩).elim

theorem Join.high (w : Join n v C L x y) (o : Order b m k n L) :
    x ≠ 0 ∧ y ≠ 0 ∧ Relay.height b y < Relay.height b x ∧ x < m ∧ 2*Relay.height b x < m := by
  obtain ⟨s,t,h,a,z,rfl,rfl,f⟩ := w
  rw [← o.exact h.1,← o.exact h.2.1]
  exact ⟨a.2.1,z.2.1,f,o.raw h.1,o.low h.1⟩

end GMP.Search.Stall

