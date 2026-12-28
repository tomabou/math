import GMP.Time.Search.CityReady

/-!
# Logical terminals and their geometric occurrences
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

def post (lives : Signal → Prop) (u : Signal) (v : Signal) :=
  lives v ∨ v = u

structure Roster (a : Station) (Z : State) (lives : Signal → Prop) : Prop where
  env : a.Valid
  stable : Stable a Z
  legal : ∀ ⦃u⦄, lives u → Flight.legal a.N u.2
  keys : ∀ ⦃u v⦄, lives u → lives v → u.pin = v.pin → u = v
  listed : ∀ i ≤ a.K, ∀ p, p ∈ (Z.office i).z.history ↔
    ∃ u, lives u ∧ a.visits u i ∧ a.signal i u = p

theorem Empty.roster (g : a.Valid) (h : Empty a Z y) : Roster a Z (fun _ => False) := by
  refine ⟨g,h.stable,fun _ u => u.elim,fun _ _ u => u.elim,?_⟩
  intro i e p
  simp [h.history i e]

theorem Roster.extend (w : Roster a Z lives) (h : Entry a u Z x y Z' x' y')
    (m : Flight.legal a.N u.2) (d : ∀ v, lives v → v.pin ≠ u.pin) :
    Roster a Z' (post lives u) := by
  refine ⟨w.env,h.stable,?_,?_,?_⟩
  · rintro v (k|rfl)
    · exact w.legal k
    exact m
  · rintro v v' (k|e) (k'|e') l
    · exact w.keys k k' l
    · exact (d _ k (l.trans (congrArg Signal.pin e'))).elim
    · exact (d _ k' (l.symm.trans (congrArg Signal.pin e))).elim
    exact e.trans e'.symm
  intro i t p
  rw [h.history _ t,List.mem_append,w.listed _ t]
  have f : p ∈ (if a.visits u i then [a.signal i u] else []) ↔
      a.visits u i ∧ a.signal i u = p := by
    by_cases e : a.visits u i <;> simp [e,eq_comm]
  rw [f]
  constructor
  · rintro (⟨v,k,r,g⟩|⟨r,g⟩)
    · exact ⟨v,.inl k,r,g⟩
    exact ⟨u,.inr rfl,r,g⟩
  rintro ⟨v,k|rfl,r,g⟩
  · exact .inl ⟨v,k,r,g⟩
  exact .inr ⟨r,g⟩

theorem Roster.piece (w : Roster a Z lives) (h : lives u) (m : a.visits u i) :
    a.signal i u ∈ (Z.office i).z.history :=
  (w.listed _ (w.env.bound m) _).mpr ⟨_,h,m,rfl⟩

theorem Roster.clock (w : Roster a Z lives) (h : lives u) (q : Dated a Z c)
    (i : ℕ) (r : a.visits u i) : u.time < c :=
  (q i (w.env.bound r)).2 _ (w.piece h r)

theorem Station.Valid.root (g : a.Valid) (u : Signal) : a.visits u a.K := by
  unfold Station.visits Flight.sites
  split
  · exact ⟨g.shape,0,rfl⟩
  exact ⟨g.shape,_,.inl rfl,0,rfl⟩

end GMP.Search.City

/-!
# Classification of all created arcs including inherited terminal links
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

def Assigned (a : Station) (Z : State) (i : ℕ) (u : Signal) :=
  (Z.office i).E (a.signal i u)

inductive Edge (a : Station) (Z : State) (lives : Signal → Prop) : Pin → Pin → Prop where
  | start {i : ℕ} {u : Signal} {β : Pin} : lives u → a.visits u i → u.2.1 = true →
      Assigned a Z i u β → Edge a Z lives u.pin β
  | link {i j : ℕ} {α β : Pin} : i ≤ a.K → (Z.atSite i).tree.node j → (Z.atSite i).Static j α β →
      Edge a Z lives α β
  | stop {i : ℕ} {u : Signal} {α : Pin} : lives u → a.visits u i → u.2.1 = false →
      Assigned a Z i u α → Edge a Z lives α u.pin

theorem Roster.edge (w : Roster a Z lives) :
    Arcs a Z α β ↔ Edge a Z lives α β := by
  constructor
  · rintro ⟨i,s,⟨j,n,e⟩|⟨p,v,t⟩⟩
    · exact .link s n e
    obtain ⟨f,h,k,rfl⟩ := (w.listed i s p).mp v
    change (if f.2.1 then Print.source f.id _ else Print.sink f.id _) α β at t
    cases d : f.2.1 with
    | true =>
      simp only [d,ite_true,Print.source] at t
      rw [show α=f.pin by rw [Signal.pin,d]; exact t.1]
      exact .start h k d t.2
    | false =>
      simp only [d,Bool.false_eq_true,ite_false,Print.sink] at t
      rw [show β=f.pin by rw [Signal.pin,d]; exact t.2]
      exact .stop h k d t.1
  intro h
  cases h with
  | @start i t _ k f e g =>
    refine ⟨i,w.env.bound f,.inr ⟨_,w.piece k f,?_⟩⟩
    change (if t.2.1 then Print.source t.id _ else Print.sink t.id _) _ _
    rw [ite_eq_left e,Signal.pin,e]
    exact ⟨rfl,g⟩
  | link s n e => exact ⟨_,s,.inl ⟨_,n,e⟩⟩
  | @stop i t _ k f e g =>
    refine ⟨i,w.env.bound f,.inr ⟨_,w.piece k f,?_⟩⟩
    change (if t.2.1 then Print.source t.id _ else Print.sink t.id _) _ _
    rw [Signal.pin,e,ite_eq_right (by decide)]
    exact ⟨g,rfl⟩

theorem Roster.assigned (w : Roster a Z lives) (h : lives u) (m : a.visits u i)
    (q : Assigned a Z i u α) : (Z.atSite i).live α :=
  (w.stable.good _ (w.env.bound m)).wired.active (w.piece h m) q

theorem live_pair {s : Site} (f : s.live α) : ¬ terminal α ∧ s.site = (group α).1 := by
  cases α with
  | pole => contradiction
  | port | gate | span => exact ⟨id,f.1⟩

theorem Stable.owner (s : Stable a Z) (m : i ≤ a.K)
    (q : (Z.atSite i).live α) : i = (group α).1 :=
  (s.good _ m).site.symm.trans (live_pair q).2

end GMP.Search.City

/-!
# The message carried by every reachable relay
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

abbrev Path (a : Station) (Z : State) := _root_.Relation.ReflTransGen (Arcs a Z)

def Carries (a : Station) (Z : State) (u : Signal) (i : ℕ) (α : Pin) :=
  let p := a.signal i u
  (Z.atSite i).carries p.time p.rank p.col α

def Reached (a : Station) (Z : State) (lives : Signal → Prop) (u : Signal) (α : Pin) :=
  α = u.pin ∨ (∃ i, a.visits u i ∧ Carries a Z u i α) ∨
    ∃ v, lives v ∧ Hits a u v ∧ α = v.pin

theorem onPin (u : Signal) : terminal u.pin := trivial

theorem Reached.pole (z : Reached a Z lives u v.pin) (w : Roster a Z lives)
    (p : lives u) (q : lives v) : v = u ∨ Hits a u v := by
  rcases z with e|⟨i,_,f⟩|⟨j,h,k,m⟩
  · exact .inl (w.keys q p e)
  · exact False.elim f
  rw [w.keys q h m]
  exact .inr k

theorem Reached.relay (z : Reached a Z lives u α) (w : Roster a Z lives)
    (m : i ≤ a.K) (f : (Z.atSite i).live α) : a.visits u i ∧ Carries a Z u i α := by
  rcases z with e|⟨j,h,r⟩|⟨_,_,_,e⟩
  · exact ((live_pair f).1 (e.symm ▸ onPin _)).elim
  · rw [(w.stable.owner m f).trans
      (w.stable.owner (w.env.bound h) (Site.energized r)).symm]
    exact ⟨h,r⟩
  exact ((live_pair f).1 (e.symm ▸ onPin _)).elim

theorem Reached.step (q : Reached a Z lives u α) (w : Roster a Z lives)
    (p : lives u) (e : u.2.1 = true) (t : Arcs a Z α β) :
    Reached a Z lives u β := by
  cases w.edge.mp t with
  | @start i f _ l k h g =>
    have y : f = u := (q.pole w p l).resolve_right fun d =>
      Bool.false_ne_true (d.2.1.symm.trans h)
    subst f
    exact .inr (.inl ⟨i,k,
      ((w.stable.good _ (w.env.bound k)).wired.inlet (w.piece p k) e).legal _ g⟩)
  | @link i j _ _ m n s =>
    have o := (w.stable.good _ m).wired
    obtain ⟨k,r⟩ := q.relay w m (o.good.active n s).1
    exact .inr (.inl ⟨_,k,o.good.propagate (o.valid _ (w.piece p k)).rank.2 n s r⟩)
  | @stop i f _ l k h g =>
    have m := w.env.bound k
    have o := w.stable.good _ m
    obtain ⟨n,r⟩ := q.relay w m (w.assigned l k g)
    have t := (o.wired.assigned (w.piece p n) (w.piece l k) e h).mpr (.inl ⟨_,g,r⟩)
    exact .inr (.inr ⟨f,l,((o.hit w.env (w.legal p) (w.legal l) n k).mp t).1,rfl⟩)

theorem Roster.sound (w : Roster a Z lives) (p : lives u) (q : lives v)
    (e : u.2.1 = true) (f : v.2.1 = false) (h : Path a Z u.pin v.pin) :
    Hits a u v := by
  have o {α} (d : Path a Z u.pin α) : Reached a Z lives u α := by
    induction d with
    | refl => exact .inl rfl
    | tail _ k ih => exact ih.step w p e k
  exact ((o h).pole w p q).resolve_left fun r =>
    Bool.false_ne_true (f.symm.trans ((congrArg (fun s : Signal => s.2.1) r).trans e))

end GMP.Search.City

/-!
# Every contact is covered by the propagated or the miniature graph
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

def Nearby (a : Station) (Z : State) (u v : Signal) :=
  ∃ i ≤ a.K, a.visits u i ∧ a.visits v i ∧
    Depot.localPair (Z.office i).z (a.signal i u) (a.signal i v)

theorem Roster.reach (w : Roster a Z lives) (p : lives u) (e : u.2.1 = true)
    (m : a.visits u i) (q : Carries a Z u i α) : Path a Z u.pin α := by
  have b := w.env.bound m
  have k := (w.stable.good _ b).wired
  have z := k.inlet (w.piece p m) e
  have r := z.complete (Path a Z u.pin)
    (fun _ t => .single (w.edge.mpr (.start p m e t)))
    (fun n t h => h.tail (w.edge.mpr (.link b n t)))
  exact r.complete k.good q

theorem Roster.exact (w : Roster a Z lives) (p : lives u) (q : lives v)
    (e : u.2.1 = true) (f : v.2.1 = false) :
    Hits a u v ↔ Path a Z u.pin v.pin ∨ Nearby a Z u v := by
  constructor
  · intro c
    obtain ⟨i,b,_⟩ := w.env.pair (w.legal p) (w.legal q) c
    have h := w.env.bound b.1
    have o := w.stable.good _ h
    have s := (o.hit w.env (w.legal p) (w.legal q) b.1 b.2.1).mpr ⟨c,b⟩
    rcases o.wired.cover (w.piece p b.1) (w.piece q b.2.1) s with ⟨d,t,z⟩|y
    · exact .inl ((w.reach p e b.1 z).tail (w.edge.mpr (.stop q b.2.1 f t)))
    exact .inr ⟨i,h,b.1,b.2.1,y⟩
  rintro (d|⟨i,b,h,k,_,_,_,s,_⟩)
  · exact w.sound p q e f d
  exact (((w.stable.good _ b).hit w.env (w.legal p) (w.legal q) h k).mp s).1

end GMP.Search.City

/-!
# The physical insertion date of a terminal or relay
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

def Known (a : Station) (Z : State) (lives : Signal → Prop) (p : Pin) :=
  (∃ u, lives u ∧ u.pin = p) ∨ ∃ i ≤ a.K, (Z.atSite i).live p

noncomputable def born (Z : State) (lives : Signal → Prop) (p : Pin) :=
  if h : ∃ u, lives u ∧ u.pin = p then h.choose.time else
    (Z.atSite (group p).1).born p

theorem Roster.date (w : Roster a Z lives) (p : lives u) :
    born Z lives u.pin = u.time := by
  have q : ∃ v, lives v ∧ v.pin = u.pin := ⟨_,p,rfl⟩
  rw [born,dite_eq_left q,w.keys q.choose_spec.1 p q.choose_spec.2]

theorem Stable.date (w : Stable a Z) (m : i ≤ a.K)
    (h : (Z.atSite i).live α) (lives : Signal → Prop) :
    born Z lives α = (Z.atSite i).born α := by
  have n : ¬ ∃ u, lives u ∧ u.pin = α := by
    rintro ⟨u,_,rfl⟩
    exact False.elim h
  rw [born,dite_eq_right n,← w.owner m h]

theorem Known.early (p : Known a Z lives α)
    (w : Roster a Z lives) (h : Dated a Z c) : born Z lives α < c := by
  rcases p with ⟨u,v,rfl⟩|⟨i,m,r⟩
  · rw [w.date v]
    exact w.clock v h _ (w.env.root u)
  rw [w.stable.date m r]
  exact (h i m).1 _ r.home

theorem Entry.remains (e : Entry a u Z x y Z' x' y') (w : Roster a Z lives)
    (w' : Roster a Z' (post lives u)) (p : Known a Z lives α) :
    Known a Z' (post lives u) α ∧ born Z' (post lives u) α = born Z lives α := by
  rcases p with ⟨v,h,rfl⟩|⟨i,m,r⟩
  · exact ⟨.inl ⟨v,.inl h,rfl⟩,(w'.date (.inl h)).trans (w.date h).symm⟩
  have f := e.extend i m
  have d := f.live r
  refine ⟨.inr ⟨i,m,d⟩,?_⟩
  rw [w.stable.date m r,e.stable.date m d]
  exact f.birth _ r.home.2

theorem Entry.current (e : Entry a u Z x y Z' x' y') (w' : Roster a Z' (post lives u))
    (p : OnDay a u Z' α) :
    Known a Z' (post lives u) α ∧ born Z' (post lives u) α = u.time := by
  rcases p with v|⟨i,m,r,s⟩
  · subst α
    exact ⟨.inl ⟨u,.inr rfl,rfl⟩,w'.date (.inr rfl)⟩
  exact ⟨.inr ⟨i,m,r⟩,(e.stable.date m r _).trans s⟩

end GMP.Search.City

/-!
# Temporal monotonicity on both halves of the directed graph
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

theorem Roster.ends (w : Roster a Z lives) (t : Arcs a Z α β) :
    Known a Z lives α ∧ Known a Z lives β := by
  cases w.edge.mp t with
  | start p m _ h =>
    exact ⟨.inl ⟨_,p,rfl⟩,.inr ⟨_,w.env.bound m,w.assigned p m h⟩⟩
  | link m n e =>
    obtain ⟨d,r⟩ := (w.stable.good _ m).wired.good.active n e
    exact ⟨.inr ⟨_,m,d⟩,.inr ⟨_,m,r⟩⟩
  | stop p m _ h =>
    exact ⟨.inr ⟨_,w.env.bound m,w.assigned p m h⟩,.inl ⟨_,p,rfl⟩⟩

theorem pin_left (u : Signal) : left u.pin = u.2.1 := rfl

theorem Roster.ordered (w : Roster a Z lives) (t : Arcs a Z α β) :
    Site.Ordered α β (born Z lives α) (born Z lives β) := by
  cases w.edge.mp t with
  | @start i r v p m d h =>
    have r₀ := w.env.bound m
    have k := (w.stable.good _ r₀).wired.inlet (w.piece p m) d
    have q := k.legal _ h
    rw [w.date p,w.stable.date r₀ (w.assigned p m h)]
    constructor
    · rw [pin_left,d]
      exact fun e => (Bool.false_ne_true e.symm).elim
    obtain ⟨j,b,rfl⟩ := k.ports _ h
    intro e
    refine ⟨d,?_⟩
    exact q.2.1.2.2.resolve_left fun y => by
      rw [left,y] at e
      contradiction
  | link m n e =>
    have o := w.stable.good _ m
    obtain ⟨d,r⟩ := o.wired.good.active n e
    rw [w.stable.date m d,w.stable.date m r]
    exact o.wired.good.ordered o.ready.sync n e
  | stop p m d h =>
    have r₀ := w.env.bound m
    have k := (w.stable.good _ r₀).wired.outlet (w.piece p m) d
    rw [w.stable.date r₀ (w.assigned p m h),w.date p]
    exact ⟨fun f => ⟨d,(k.age _ h).mp f⟩,fun f =>
      (Bool.false_ne_true (d.symm.trans f)).elim⟩

theorem Roster.old_arc (w : Roster a Z lives) (t : Arcs a Z α β) (q : Path a Z β γ) :
    born Z lives β ≤ max (born Z lives α) (born Z lives γ) := by
  cases e : left β with
  | true =>
    exact ((w.ordered t).backward e).2.trans (le_max_left _ _)
  | false =>
    have u : left γ = false ∧ born Z lives β ≤ born Z lives γ := by
      induction q with
      | refl => exact ⟨e,le_rfl⟩
      | tail _ r h =>
        obtain ⟨f,z⟩ := (w.ordered r).forward h.1
        exact ⟨f,h.2.trans z⟩
    exact u.2.trans (le_max_right _ _)

end GMP.Search.City

/-!
# A bounded topological rank for simultaneous graph additions
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

/-- At a single insertion date, a rise to a parent is impossible.
Every other arc moves strictly upwards in this short list. -/
def phase (h : ℕ) : Pin → ℕ
  | .pole s _ => if s then 0 else h+5
  | .port _ _ r .. => if r then 3 else 1
  | .gate _ _ r .. => if r then 4 else 2
  | .span _ _ d .. => d+5

theorem relay_phase (q : Good a i b) (p : b.z.site.live α) :
    0 < phase a.lifts α ∧ phase a.lifts α < a.lifts+5 := by
  cases α with
  | pole => contradiction
  | port i j r | gate i j r =>
    cases r <;> simp [phase]
  | span i j d =>
    have u := p.2.2.1
    rw [q.height] at u
    simp only [phase]
    omega

theorem Static_phase (q : Good a i b) (p : b.z.site.tree.node j)
    (r : b.z.site.Static j α β) (e : b.z.site.born α = b.z.site.born β) :
    phase a.lifts α < phase a.lifts β := by
  cases r with
  | rise _ _ h => exact ((q.ranked.parent j p h).ne e.symm).elim
  | select =>
    simp only [phase]
    split <;> decide
  | link | one => simp [phase]
  | low | high =>
    simp only [phase]
    omega

theorem Roster.limit (w : Roster a Z lives) (q : Known a Z lives α) :
    phase a.lifts α ≤ a.lifts+5 := by
  rcases q with ⟨u,_,rfl⟩|⟨i,t,h⟩
  · simp only [Signal.pin,phase]
    split <;> omega
  exact (relay_phase (w.stable.good _ t) h).2.le

theorem Roster.phase (w : Roster a Z lives) (t : Arcs a Z α β)
    (e : born Z lives α = born Z lives β) :
    phase a.lifts α < phase a.lifts β := by
  cases w.edge.mp t with
  | start p m f h =>
    rw [Signal.pin,City.phase,ite_eq_left f]
    exact (relay_phase (w.stable.good _ (w.env.bound m)) (w.assigned p m h)).1
  | link m n r =>
    have o := w.stable.good _ m
    obtain ⟨d,k⟩ := o.wired.good.active n r
    rw [w.stable.date m d,w.stable.date m k] at e
    exact Static_phase o n r e
  | stop p m f h =>
    simp only [Signal.pin,City.phase,f,Bool.false_eq_true,ite_false]
    exact (relay_phase (w.stable.good _ (w.env.bound m)) (w.assigned p m h)).2

end GMP.Search.City

