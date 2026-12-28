import GMP.Time.Search.TideFlows

/-!
# One immutable geometry for the two orientations and the local calendars
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

def raw (u : Signal) := u.1.2.1
def level (u : Signal) := u.1.2.2.1
def point (u : Signal) := u.2.1

structure Config where
  a : Station
  pitch : ℕ
  limit : ℕ
  radius : ℕ
  bound : ℕ
  depth : ℕ

def Config.width (E : Config) := Guild.width E.a
def Config.slots (E : Config) := E.a.g.slots
def Config.dim (E : Config) (p : Bool) : Dimensions := (E.radius,E.a.lifts,p)
def Config.pin (E : Config) (u : Signal) := pole E.radius u

structure Book where
  Z : State
  U : Signal → Prop
  L : List Ticket
  clock : ℕ

def Book.push (B : Book) (Z : State) (u : Signal) (A : Tickets) : Book :=
  ⟨Z,post B.U u,B.L++A.toList,u.time+1⟩
noncomputable def net (E : Config) (B : Book) (p : Bool) :=
  model E.radius p E.a B.Z B.U

structure Fits (E : Config) (u : Signal) : Prop where
  id : 0 < u.id
  cap : u.id < E.radius
  key : raw u < E.limit
  day : 2*level u < E.limit
  code : level u = Relay.height E.pitch (raw u)
  target : raw u = 0 ↔ u.id ≤ E.bound

structure Good (E : Config) (B : Book) : Prop where
  names : Roster E.a B.Z B.U
  wide : Radius E.a B.U E.radius
  date : Dated E.a B.Z B.clock
  order : Guild.Chrono E.a B.Z
  cards : Printed E.a B.Z B.L
  typed : ∀ ⦃u⦄, B.U u → Fits E u
  unique : ∀ ⦃u v⦄, B.U u → B.U v → raw u ≠ 0 → raw u = raw v → u = v
  pitch : 0 < E.pitch
  depth : E.slots ≤ 2^E.depth

structure Fresh (E : Config) (B : Book) (u : Signal) : Prop where
  typed : Fits E u
  when : u.time = B.clock
  legal : Geometry.Flight.legal E.a.N u.2
  pin : ∀ v, B.U v → v.pin ≠ u.pin
  new : raw u ≠ 0 → ∀ v, B.U v → raw v ≠ raw u

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

theorem Good.time (z : Good E B) (v : B.U u) : u.time < B.clock :=
  z.names.clock v z.date _ (z.names.env.root _)

theorem Good.safe (z : Good E B) (p : Bool) : (net E B p).Safe B.clock :=
  Street.safe z.names z.wide z.date p

theorem Good.address (z : Good E B) (v : B.U u) : E.pin u < capacity E.radius :=
  address_lt z.wide.pos (z.wide.pole v)

theorem Good.inj (z : Good E B) (e : B.U u) (f : B.U v) (h : E.pin u = E.pin v) :
    u = v := pole_inj z.names z.wide e f h

end GMP.Search.District

/-!
# Physical labels, addresses and exact chronology through an insertion
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

theorem Good.push (g : Good E B) (h : Fresh E B u)
    (z : Entry E.a u B.Z #[] #[] Z A P) : Good E (B.push Z u A) := by
  have date : Dated E.a B.Z u.time := h.when.symm ▸ g.date
  have w : Radius E.a (post B.U u) E.radius :=
    ⟨by
      rintro v (v'|rfl)
      · exact g.wide.terms v'
      exact h.typed.cap, g.wide.sites,g.wide.rows,g.wide.types,g.wide.lifts,g.wide.digits⟩
  refine ⟨g.names.extend z h.legal h.pin,w,z.after,g.order.after date z,
    z.tickets _ (by simpa using g.cards),?_,?_,g.pitch,g.depth⟩
  · rintro v (v'|rfl)
    · exact g.typed v'
    exact h.typed
  rintro v w (r|rfl) (k|rfl) f e
  · exact g.unique r k f e
  · exact (h.new (e ▸ f) _ r e).elim
  · exact (h.new f _ k e.symm).elim
  rfl

theorem Good.source (g : Good E B) (m : t ∈ B.L) :
    ∃ u, B.U u ∧ Guild.Is t u := Guild.owner g.cards g.names m

theorem Good.rank (g : Good E B) :
    Stall.Order E.pitch E.limit E.slots E.width B.L := by
  refine ⟨Guild.Ledger.full g.cards g.names.stable g.order,?_,?_,?_,?_,?_⟩
  · intro t m
    have a := g.names.stable.good _ (Guild.from_any g.cards m).1
    rw [Config.width,Guild.lane_cards g.cards g.names.stable m,Depot.cards,List.length_map]
    exact a.small.room a.ready _
  · intro t m
    obtain ⟨u,h,k⟩ := g.source m
    rw [k.raw]
    exact (g.typed h).key
  · intro t m
    obtain ⟨u,h,k⟩ := g.source m
    rw [k.height]
    exact (g.typed h).day
  · intro t m
    obtain ⟨u,h,k⟩ := g.source m
    rw [k.height,k.raw]
    exact (g.typed h).code
  intro t s m n r f
  obtain ⟨u,h,p⟩ := g.source m
  obtain ⟨v,l,q⟩ := g.source n
  rw [p.raw] at r f
  rw [q.raw] at f
  rw [p.birth,q.birth,g.unique h l r f]

theorem Fresh.no_copy (h : Fresh E B u) (g : Good E B) (r : raw u ≠ 0)
    (t : Ticket) (m : t ∈ B.L) : Guild.key t ≠ raw u := by
  obtain ⟨v,l,q⟩ := g.source m
  rw [q.raw]
  exact h.new r _ l

theorem Good.inherited (g : Good E B) (h : Fresh E B u) (z : Entry E.a u B.Z #[] #[] Z A P)
    (m : t ∈ A.toList) (e : ¬Guild.old t) : Guild.Is t u := by
  have k := g.push h z
  obtain ⟨v,d,w⟩ := k.source (List.mem_append_right _ m)
  rcases d with p|rfl
  · have l : Guild.time t < u.time := by rw [w.birth,h.when]; exact g.time p
    exact (e (Guild.earlier z g.cards k.cards k.order m l)).elim
  exact w

end GMP.Search.District

/-!
# Orienting physical contacts and their local witnesses
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

def Local (E : Config) (B : Book) (p : Bool) (u v : Signal) :=
  Street.oriented p (Nearby E.a B.Z) u v

def Hit (E : Config) (p : Bool) (u v : Signal) :=
  Street.oriented p (Hits E.a) u v

def Edge (E : Config) (B : Book) (p : Bool) (C : Marks) (x y : ℕ) :=
  ∃ u v, B.U u ∧ B.U v ∧ point u = !p ∧ point v = p ∧
    raw u = x ∧ raw v = y ∧ x ≠ 0 ∧ y ≠ 0 ∧ C.L y ∧ Hit E p u v

def Target (E : Config) (B : Book) (p : Bool) (y i : ℕ) :=
  ∃ u v, B.U u ∧ B.U v ∧ point u = !p ∧ point v = p ∧
    raw u = 0 ∧ raw v = y ∧ u.id = i ∧ Hit E p u v

theorem role (z : Guild.Is t u) (p : Bool) :
    (Stall.role p t = true ↔ point u = !p) ∧
      (Stall.role p t = false ↔ point u = p) := by
  cases p <;> cases e : u.2.1 <;> simp [Stall.role,z.side,point,e]

theorem read_key (z : Guild.Is t u) : Guild.key t = District.raw u := z.raw

theorem Good.local (g : Good E B) (l : B.U u) (h : B.U v) (p : Bool) :
    Local E B p u v ↔ ∃ t s, Stall.Arc E.width p B.L t s ∧ Guild.Is t u ∧ Guild.Is s v := by
  cases p
  · change Nearby E.a B.Z u v ↔ _
    rw [← Guild.on_row g.names g.cards l h]
    constructor
    · rintro ⟨t,x,s,y,w,r,m,f⟩
      exact ⟨t,s,⟨x,y,m,f⟩,w,r⟩
    rintro ⟨t,s,⟨x,y,m,f⟩,w,r⟩
    exact ⟨t,x,s,y,w,r,m,f⟩
  change Nearby E.a B.Z v u ↔ _
  rw [← Guild.on_row g.names g.cards h l]
  constructor
  · rintro ⟨s,y,t,x,r,w,m,f⟩
    exact ⟨t,s,⟨x,y,m.symm,f⟩,w,r⟩
  rintro ⟨t,s,⟨x,y,m,f⟩,w,r⟩
  exact ⟨s,y,t,x,r,w,m.symm,f⟩

theorem Good.edge (g : Good E B) (l : B.U u) (h : B.U v)
    (d : point u = !p) (a : point v = p) :
    Hit E p u v ↔ (net E B p).reaches (E.pin u) (E.pin v) ∨
      ∃ t s, Stall.Arc E.width p B.L t s ∧ Guild.Is t u ∧ Guild.Is s v :=
  (Street.exact g.names g.wide l h d a).trans (or_congr Iff.rfl (g.local l h p))

theorem Good.hit (g : Good E B) (l : B.U u) (h : B.U v)
    (d : point u = !p) (a : point v = p)
    (e : Stall.Arc E.width p B.L t s) (u' : Guild.Is t u) (v' : Guild.Is s v) :
    Hit E p u v := (g.edge l h d a).mpr (.inr ⟨_,_,e,u',v'⟩)

end GMP.Search.District

/-!
# All local Join and Grow records denote genuine raw contacts
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

theorem Good.join (g : Good E B)
    (e : Stall.Join E.width p C B.L x y) :
    Edge E B p C x y ∧ Relay.HighSide E.pitch x y := by
  obtain ⟨s,t,h,a,d,rfl,rfl,l⟩ := e
  obtain ⟨u,k,z⟩ := g.source h.1
  obtain ⟨v,w,m⟩ := g.source h.2.1
  have left := (role z p).1.mp a.1
  have right := (role m p).2.mp d.1
  refine ⟨⟨u,v,k,w,left,right,(read_key z).symm,(read_key m).symm,
    a.2.1,d.2.1,((Stall.down_eq d.1).mp d).2,g.hit k w left right h z m⟩,?_⟩
  unfold Relay.HighSide
  rwa [← g.rank.exact h.1,← g.rank.exact h.2.1]

theorem Good.grow (g : Good E B)
    (e : Stall.Grow E.width p B.L y i) : Target E B p y i := by
  obtain ⟨s,t,h,⟨k,d⟩,l,rfl,rfl⟩ := e
  obtain ⟨u,r,z⟩ := g.source h.1
  obtain ⟨v,w,m⟩ := g.source h.2.1
  have left := (role z p).1.mp d
  have right := (role m p).2.mp l
  exact ⟨u,v,r,w,left,right,(read_key z).symm.trans k,(read_key m).symm,z.id.symm,
    g.hit r w left right h z m⟩

def sources (E : Config) (B : Book) (p : Bool) : Links :=
  fun i x => ∃ u, B.U u ∧ point u = !p ∧ raw u ≠ 0 ∧ i = E.pin u ∧ x = raw u

def sinks (E : Config) (B : Book) (p : Bool) (C : Marks) : Links :=
  fun i y => ∃ v, B.U v ∧ point v = p ∧ raw v ≠ 0 ∧ C.L (raw v) ∧ i = E.pin v ∧ y = raw v

def through (E : Config) (B : Book) (p : Bool) (C : Marks) :=
  Relay.Connects (net E B p) (sources E B p) (sinks E B p C)

theorem Good.through (g : Good E B) (w : through E B p C x y) :
    Edge E B p C x y := by
  obtain ⟨i,⟨_,⟨u,r,z,d,rfl,rfl⟩,h⟩,_,⟨v,s,a,l,k,rfl,rfl⟩,m⟩ := w
  exact ⟨u,v,r,s,z,a,rfl,rfl,d,l,k,(g.edge r s z a).mpr (.inl (h.trans m))⟩

theorem Good.ends (g : Good E B) (p : Bool) (C : Marks) :
    Relay.Ends (net E B p) (sources E B p) (sinks E B p C) := by
  constructor
  · rintro _ _ _ ⟨u,r,_,_,_,rfl,rfl⟩ ⟨v,s,_,_,_,l,rfl⟩
    rw [g.inj r s l]
  · rintro _ _ _ ⟨u,r,k,_,_,rfl,rfl⟩
    exact no_exit g.names g.wide r k
  rintro _ _ _ ⟨u,r,a,_,rfl,rfl⟩ ⟨v,s,k,_,_,l,rfl⟩
  rw [g.inj r s l,k] at a
  cases p <;> contradiction

end GMP.Search.District

/-!
# Completeness of the two kinds of physical witnesses
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

theorem Good.split (g : Good E B) (w : Edge E B p C x y)
    (a : C.H x) (r : Relay.HighSide E.pitch x y) :
    District.through E B p C x y ∨ Stall.Join E.width p C B.L x y := by
  obtain ⟨u,v,k,h,z,t,rfl,rfl,d,l,f,m⟩ := w
  rcases (g.edge k h z t).mp m with r|⟨s,t',e,b,b'⟩
  · exact .inl ⟨_,⟨_,⟨_,k,z,d,rfl,rfl⟩,.refl⟩,_,⟨_,h,t,l,f,rfl,rfl⟩,r⟩
  refine .inr ⟨s,t',e,(Stall.up_eq ((role b p).1.mpr z)).mpr ?_,
    (Stall.down_eq ((role b' p).2.mpr t)).mpr ?_,read_key b,read_key b',?_⟩
  · rw [read_key b]
    exact ⟨d,a⟩
  · rw [read_key b']
    exact ⟨l,f⟩
  rw [g.rank.exact e.1,g.rank.exact e.2.1,read_key b,read_key b']
  exact r

def Remote (E : Config) (B : Book) (p : Bool) (y i : ℕ) :=
  ∃ u v, B.U u ∧ B.U v ∧ point u = !p ∧ point v = p ∧ raw u = 0 ∧ raw v = y ∧
    u.id = i ∧ (net E B p).reaches (E.pin u) (E.pin v)

theorem Good.target (g : Good E B) (l : Target E B p y i) :
    Remote E B p y i ∨ Stall.Grow E.width p B.L y i := by
  obtain ⟨u,v,k,h,z,t,d,rfl,rfl,m⟩ := l
  rcases (g.edge k h z t).mp m with r|⟨s,t',e,b,b'⟩
  · exact .inl ⟨_,_,k,h,z,t,d,rfl,rfl,r⟩
  exact .inr ⟨s,t',e,⟨(read_key b).trans d,(role b p).1.mpr z⟩,
    (role b' p).2.mpr t,read_key b',b.id⟩

theorem Good.remote (g : Good E B) (l : Remote E B p y i) : Target E B p y i := by
  obtain ⟨u,v,k,h,z,t,d,rfl,rfl,m⟩ := l
  exact ⟨_,_,k,h,z,t,d,rfl,rfl,(g.edge k h z t).mpr (.inl m)⟩

theorem Edge.pos (e : Edge E B p C x y) : x ≠ 0 ∧ y ≠ 0 ∧ C.L y := by
  obtain ⟨_,_,_,_,_,_,_,_,x,y,h,_⟩ := e
  exact ⟨x,y,h⟩

end GMP.Search.District

/-!
# Domain updates at a signal birth or a low activation
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

def stamp (p : Bool) (u : Signal) := if point u = !p then raw u else 0

theorem stamp_pos (e : stamp p u ≠ 0) :
    point u = !p ∧ raw u ≠ 0 ∧ stamp p u = raw u := by
  unfold stamp at *
  split at e
  · exact ⟨by assumption,e,ite_eq_left (by assumption)⟩
  exact (e rfl).elim

theorem source_push (E : Config) (B : Book) (p : Bool) (Z : State) (u : Signal)
    (A : Tickets) :
    sources E (B.push Z u A) p = Relay.extend (sources E B p) (E.pin u) (stamp p u) := by
  ext i x
  constructor
  · rintro ⟨v,h|rfl,t,z,rfl,rfl⟩
    · exact .inl ⟨_,h,t,z,rfl,rfl⟩
    rw [stamp,ite_eq_left t]
    exact .inr ⟨z,rfl,rfl⟩
  rintro (⟨v,h,t,z,rfl,rfl⟩|⟨z,rfl,rfl⟩)
  · exact ⟨v,.inl h,t,z,rfl,rfl⟩
  obtain ⟨l,t,m⟩ := stamp_pos z
  exact ⟨u,.inr rfl,l,t,rfl,m⟩

theorem sink_push (h : raw u ≠ 0 → ¬C.L (raw u)) (E : Config) (B : Book)
    (p : Bool) (Z : State) (A : Tickets) :
    sinks E (B.push Z u A) p C = sinks E B p C := by
  ext i y
  constructor
  · rintro ⟨v,k|rfl,t,d,r,f,m⟩
    · exact ⟨v,k,t,d,r,f,m⟩
    exact (h d r).elim
  rintro ⟨v,k,t⟩
  exact ⟨v,.inl k,t⟩

theorem sink_on (g : Good E B) (e : B.U u) (b : raw u ≠ 0) (h : point u = p)
    (C : Marks) : sinks E B p (C.set false (raw u)) =
      Hub.Extend (sinks E B p C) (E.pin u) (raw u) := by
  ext i y
  constructor
  · rintro ⟨v,k,t,d,r|r,rfl,rfl⟩
    · exact .inl ⟨v,k,t,d,r,rfl,rfl⟩
    rw [g.unique k e d r]
    exact .inr ⟨rfl,rfl⟩
  rintro (⟨v,k,t,d,r,rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨v,k,t,d,.inl r,rfl,rfl⟩
  exact ⟨u,e,h,b,.inr rfl,rfl,rfl⟩

theorem sink_off (g : Good E B) (e : B.U u) (h : point u ≠ p) (C : Marks) :
    sinks E B p (C.set false (raw u)) = sinks E B p C := by
  ext i y
  constructor
  · rintro ⟨v,k,t,d,r|r,rfl,rfl⟩
    · exact ⟨v,k,t,d,r,rfl,rfl⟩
    rw [g.unique k e d r] at t
    exact (h t).elim
  rintro ⟨v,k,t,d,r,f,m⟩
  exact ⟨v,k,t,d,.inl r,f,m⟩

end GMP.Search.District

/-!
# Release inequalities for a just-born scan and the low wave
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

structure Release (E : Config) (B : Book) (C : Marks) (d x : ℕ) (u : Signal) : Prop where
  asleep : raw u ≠ 0 → ¬C.L (raw u)
  time : ∀ ⦃v p⦄, B.U v → point u = !p → point v = p → raw u ≠ 0 → raw v ≠ 0 →
    C.L (raw v) → Hit E p u v → level v < level u →
    Relay.atTime d x < Relay.due E.pitch (raw u) (raw v) ∧
      (C.H (raw u) → d < level u + level v)

theorem Fits.small (g : Fits E u) : Tray.Small E.pitch E.limit (raw u) := by
  exact ⟨g.key,by rw [← g.code]; exact g.day⟩

theorem Fits.stamp (g : Fits E u) (z : stamp p u ≠ 0) :
    Tray.Small E.pitch E.limit (stamp p u) := (stamp_pos z).2.2.symm ▸ g.small

theorem Good.insertion (z : Good E B) (m : Fresh E B u)
    (e : Entry E.a u B.Z #[] #[] Z A P) (w : Release E B C d x u)
    {R : Links} (p : Bool)
    (a : (net E B p).Grows (net E (B.push Z u A) p) u.time R) :
    Relay.Insertion (net E B p) (net E (B.push Z u A) p) (sources E B p) (sinks E B p C)
      E.pitch (Relay.atTime d x) (E.pin u) (stamp p u) := by
  have h := z.push m e
  have g : (B.push Z u A).U u := .inr rfl
  constructor
  · intro _
    obtain ⟨r,t⟩ := pole_on h.names h.wide g p
    refine ⟨r,fun v => ?_⟩
    have l := (a.old v).2.trans_lt (a.before.clock v)
    exact l.ne t
  · intro i y j f
    rw [← source_push E B p Z u A] at f
    obtain ⟨v,l,b,_,rfl,_⟩ := f
    exact no_entry h.names h.wide l b
  intro t y u' s
  obtain ⟨r,b,f⟩ := stamp_pos t
  obtain ⟨i,⟨v,l,q,c,k,rfl,rfl⟩,d⟩ := u'
  rw [f] at s ⊢
  have hit := (h.edge g (.inl l) r q).mpr (.inl d)
  have age : level v < level u := by rw [(z.typed l).code,m.typed.code]; exact s
  exact (w.time l r q b c k hit age).1

theorem Good.wake (z : Good E B) (e : B.U u) (r : raw u ≠ 0) (h : Stall.Last C (raw u))
    (l : d ≤ 2*level u) (p : Bool) (x : ℕ) :
    Relay.Activation (net E B p) (sinks E B p C) E.pitch (Relay.atTime d x)
      (E.pin u) (raw u) := by
  refine ⟨(pole_on z.names z.wide e p).1,Nat.pos_of_ne_zero r,?_,?_⟩
  · rintro _ _ ⟨_,_,_,_,s,_,rfl⟩
    exact (h _ s).le
  intro i v
  apply Relay.atTime_lt.mpr
  left
  rw [(z.typed e).code] at l
  exact l.trans_lt (Relay.ahead v)

end GMP.Search.District

/-!
# Inherited pairs are never processed twice, including split-day activations
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

theorem asleep (g : Good E B) (h : Fresh E B u) (z : Entry E.a u B.Z #[] #[] Z A P)
    (w : Release E B C d x u) (m : t ∈ A.toList) (a : Stall.down p C t) :
    Guild.old t := by
  by_contra d
  have b := read_key (g.inherited h z m d)
  have l := (Stall.down_eq a.1).mp a
  rw [b] at l
  exact w.asleep l.1 l.2

theorem no_old (g : Good E B) (h : Fresh E B u) (z : Entry E.a u B.Z #[] #[] Z A P)
    (w : Release E B C d x u) (m : t ∈ A.toList)
    (l : s ∈ B.L++A.toList) (r : Guild.row E.width t = Guild.row E.width s)
    (a : Stall.down p C s) (f : Stall.directs p t s) : ¬Guild.old t := by
  intro v
  apply Stall.no_touch p v _ f
  rcases List.mem_append.mp l with k|k
  · have u := (g.push h z).rank.order (Guild.row E.width s)
    change (Guild.lane E.width (B.L++A.toList) _).Pairwise _ at u
    rw [Guild.lane_append,List.pairwise_append] at u
    exact (u.2.2 s (Guild.in_lane.mpr ⟨k,rfl⟩) t (Guild.in_lane.mpr ⟨m,r⟩)).2 v
  exact asleep g h z w k a

theorem Good.admit (g : Good E B) (h : Fresh E B u)
    (z : Entry E.a u B.Z #[] #[] Z A P)
    (w : Release E B C d x u) (p : Bool) : Quay.All E.width p C d B.L A.toList := by
  intro t m
  refine ⟨asleep g h z w m,?_⟩
  intro e s l r a f y
  have v := no_old g h z w m l r a f
  have b := g.inherited h z m v
  have g' := g.push h z
  obtain ⟨v,k,q⟩ := g'.source l
  have j := (Stall.up_eq e.1).mp e
  have i := (Stall.down_eq a.1).mp a
  rw [read_key b] at j
  rw [read_key q] at i
  have k' : B.U v := k.resolve_right (fun e => w.asleep (e ▸ i.1) (e ▸ i.2))
  have l' := (role b p).1.mp e.1
  have r' := (role q p).2.mp a.1
  have hit := g'.hit (.inr rfl) k l' r' (s:=s) (t:=t)
    ⟨List.mem_append_right _ m,l,r,f⟩ b q
  rw [b.height,q.height] at y ⊢
  exact (w.time k' l' r' j.1 i.1 i.2 hit y).2 j.2

theorem future (o : Stall.Order b m k n l) (v : 2*Relay.height b y ≥ d)
    (p : Bool) (C : Marks) : Stall.Future n p C d y l := by
  rintro t s _ h _ _ _ r _ f
  rw [← r,← o.exact h] at v
  omega

end GMP.Search.District

/-!
# One release invariant for the asynchronous and miniature calendars
-/

namespace GMP.Search.District

open GMP.Cost hiding combine choice
open GMP.Queries.Digit Wire City Street
open Desk (Library)
open Stall (Marks)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {u v w : Signal} {t s : Ticket} {a : Station} {Z : State} {U : Signal → Prop}
  {b m n i j k r d c x y h f g : ℕ} {p : Bool} {E : Config} {B B' : Book}
  {C : Marks} {P : Batch} {A : Tickets} {l : List Ticket}

def Newer (E : Config) (B : Book) (C : Marks) (d : ℕ) :=
  ∀ ⦃p i j⦄, Edge E B p C i j → Relay.HighSide E.pitch i j →
    ¬C.H i → d ≤ Relay.day E.pitch i j

def Range (E : Config) (B : Book) (C : Marks) (d f : ℕ) :=
  ∀ ⦃p i j⦄, Edge E B p C i j → d < Relay.day E.pitch i j → f ≤ Relay.day E.pitch i j

theorem Newer.time (a : Newer E B C d) (z : Good E B) (p : Bool)
    (w : ¬C.H y) (r : y ≠ 0) : Stall.OnTime E.width p C d y B.L := by
  intro t s u v m e r' c x q
  have g := z.rank
  have h : Stall.up p (C.set true y) t := (Stall.set_high r).mpr (Or.inr ⟨rfl,e,r'⟩)
  have l : Stall.Join E.width p (C.set true y) B.L y (Guild.key s) :=
    ⟨t,s,⟨u,v,m,x⟩,h,(Stall.set_low r).mpr (Or.inl c),r',rfl,q⟩
  obtain ⟨f,k⟩ := z.join l
  have p' : Edge E B p C y (Guild.key s) := by
    obtain ⟨i,j,o,b,c,t,r,h,d,e,p,q⟩ := f
    exact ⟨i,j,o,b,c,t,r,h,d,e,p,q⟩
  rw [g.exact u,g.exact v,r']
  exact a p' k w

theorem Newer.next (w : Newer E B C d) (y : ℕ) :
    Newer E B (C.set true y) d := by
  rintro p i j ⟨u,v,a,b,c,e,f,g,k,l,m,r⟩ h n
  exact w (p:=p) ⟨u,v,a,b,c,e,f,g,k,l,m,r⟩ h (fun e => n (.inl e))

theorem Newer.push (w : Newer E B C d) (z : Good E B) (m : Fresh E B u)
    (a : Release E B C d x u) (Z : State) (A : Tickets) :
    Newer E (B.push Z u A) C d := by
  rintro p i j ⟨t,v,h,f,c,p',rfl,rfl,e,b,k,l⟩ g n
  have f' : B.U v := f.resolve_right (fun s => a.asleep (s ▸ b) (s ▸ k))
  rcases h with h|rfl
  · exact w (p:=p) ⟨t,v,h,f',c,p',rfl,rfl,e,b,k,l⟩ g n
  have age : level v < level t := by
    rw [(z.typed f').code,m.typed.code]
    exact g
  have t := Relay.atTime_lt.mp (a.time f' c p' e b k l age).1
  exact t.elim le_of_lt (fun k => k.1.le)

theorem Range.gap (w : Range E B C d f) (z : Good E B) (p : Bool) :
    Stall.Gap E.pitch E.width p C B.L d f :=
  fun _ _ e => w (z.join e).1

end GMP.Search.District

