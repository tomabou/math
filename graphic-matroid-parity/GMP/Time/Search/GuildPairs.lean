import GMP.Time.Search.HarborStart

/-!
# Physical miniature-graph labels and clock ownership
-/

namespace GMP.Search.Guild

open GMP.Cost hiding combine
open GMP.Queries.Digit Wire City Depot
open Wire.Locker (Ticket Tickets note)
open scoped Classical
open Street (Pair)

variable {a : Station} {Z Z' : State} {U : Signal → Prop} {s t h : Ticket}
  {u v : Signal} {i j c d g m n k : ℕ} {L L' R : List Ticket} {p q : Piece}
  {b b' : Wire.Site} {A : Tickets} {y : Batch}

def name (t : Ticket) := t.2.1.1
def src (t : Ticket) := t.2.1.2.1
def time (t : Ticket) := t.2.1.2.2
def sample (t : Ticket) := t.2.2
def key (t : Ticket) := Mini.key (sample t)
def level (t : Ticket) := Mini.level (sample t)
def old (t : Ticket) := Mini.inherited (sample t) = 1
def row (n : ℕ) (t : Ticket) := Tray.addr n t.1.1 t.1.2
def lane (n : ℕ) (L : List Ticket) (g : ℕ) := L.filter fun t => decide (row n t = g)
def Spot (n : ℕ) (L : List Ticket) (g i : ℕ) (t : Ticket) :=
  (lane n L g)[i]? = some t

structure Is (t : Ticket) (u : Signal) : Prop where
  id : name t = u.1.1
  side : src t = u.2.1
  birth : time t = u.time
  raw : key t = u.1.2.1
  height : level t = u.1.2.2.1

theorem Is.note (a : Station) (i j : ℕ) (b : Wire.Site) (u : Signal) :
    Is (Locker.note b j (a.signal i u)) u :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Is.unique (w : Roster a Z U) (e : U u) (f : U v)
    (m : Is t u) (r : Is t v) : u = v := by
  apply w.keys e f
  unfold Signal.pin Signal.id
  rw [← m.id,← r.id,← m.side,← r.side]

theorem in_lane : t ∈ lane n L g ↔ t ∈ L ∧ row n t = g := by simp [lane]

theorem Spot.mem (e : Spot n L g i t) : t ∈ L ∧ row n t = g :=
  in_lane.mp (List.mem_iff_getElem?.mpr ⟨_,e⟩)

theorem Spot.lt (e : Spot n L g i t) : i < (lane n L g).length :=
  (List.getElem?_eq_some_iff.mp e).choose

theorem lane_append (n g : ℕ) (L R : List Ticket) :
    lane n (L++R) g = lane n L g ++ lane n R g := List.filter_append ..

theorem lane_prefix (n g : ℕ) (e : L <+: R) : lane n L g <+: lane n R g := by
  obtain ⟨S,rfl⟩ := e
  exact ⟨lane n S g,(lane_append ..).symm⟩

theorem Spot.append (e : Spot n L g i t) (R : List Ticket) : Spot n (L++R) g i t := by
  unfold Spot
  rw [lane_append,List.getElem?_append_left e.lt]
  exact e

def width (a : Station) := a.K+1+volume a.g

def Chrono (a : Station) (Z : State) :=
  ∀ i ≤ a.K, (Z.office i).z.history.Pairwise (fun p q => p.time < q.time)

theorem Chrono.init (e : Empty a Z y) : Chrono a Z := by
  intro i m
  rw [e.history _ m]
  exact .nil

theorem Chrono.after (e : Chrono a Z) (w : Dated a Z u.time)
    (s : Entry a u Z #[] #[] Z' A y) : Chrono a Z' := by
  intro i m
  rw [s.history _ m]
  split
  · rw [List.pairwise_append]
    exact ⟨e i m,by simp,fun p r t h => List.mem_singleton.mp h ▸ (w i m).2 p r⟩
  simpa using e i m

end GMP.Search.Guild

/-!
# Exact origin of every active and retired ticket
-/

namespace GMP.Search.Guild

open GMP.Cost hiding combine
open GMP.Queries.Digit Wire City Depot
open Wire.Locker (Ticket Tickets note)
open scoped Classical
open Street (Pair)

variable {a : Station} {Z Z' : State} {U : Signal → Prop} {s t h : Ticket}
  {u v : Signal} {i j c d g m n k : ℕ} {L L' R : List Ticket} {p q : Piece}
  {b b' : Wire.Site} {A : Tickets} {y : Batch}

theorem from_line (s : Printed a Z L) (p : t ∈ L) (r : t.1 = (i,j)) :
    i ≤ a.K ∧ ∃ l ∈ archive (Z.office i).z j, note (Z.atSite i) j l = t := by
  have q : t ∈ line i j L := by simp [line,p,r]
  rw [s] at q
  split at q
  · exact ⟨by assumption,List.mem_map.mp q⟩
  exact (List.not_mem_nil q).elim

theorem from_any (s : Printed a Z L) (p : t ∈ L) :
    t.1.1 ≤ a.K ∧ ∃ l ∈ archive (Z.office t.1.1).z t.1.2,
      note (Z.atSite t.1.1) t.1.2 l = t :=
  from_line s p rfl

theorem fits (s : Printed a Z L) (w : Stable a Z) (p : t ∈ L) :
    Tray.valid (width a) t.1.1 t.1.2 := by
  obtain ⟨h,l,e,_⟩ := from_any s p
  have z := w.good _ h
  have := (archived.mp e).2.1.2.trans_le (z.counted.bound z.wired)
  unfold Tray.valid width
  omega

theorem lane_row (s : Printed a Z L) (w : Stable a Z)
    (v : Tray.valid (width a) i j) :
    lane (width a) L (Tray.addr (width a) i j) = line i j L := by
  refine List.filter_congr fun t m => ?_
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,row,
    Tray.addr_eq (fits s w m) v,Prod.ext_iff]

theorem lane_cards (s : Printed a Z L) (w : Stable a Z) (p : t ∈ L) :
    lane (width a) L (row (width a) t) = cards (Z.office t.1.1).z t.1.2 := by
  rw [row,lane_row s w (fits s w p),s,ite_eq_left (from_any s p).1]

theorem equal_rows (s : Printed a Z L) (w : Stable a Z)
    (e : h ∈ L) (f : t ∈ L) (p : row (width a) h = row (width a) t) : h.1 = t.1 :=
  Prod.ext_iff.mpr ((Tray.addr_eq (fits s w e) (fits s w f)).mp p)

theorem owner (s : Printed a Z L) (w : Roster a Z U) (p : t ∈ L) :
    ∃ u, U u ∧ Is t u := by
  obtain ⟨h,l,e,r⟩ := from_any s p
  obtain ⟨u,f,_,d⟩ := (w.listed _ h l).mp (archived.mp e).1
  refine ⟨u,f,?_⟩
  conv => lhs; rw [← r,← d]
  exact Is.note ..

theorem printed (s : Printed a Z L) (m : i ≤ a.K) (e : p ∈ archive (Z.office i).z j) :
    note (Z.atSite i) j p ∈ L := by
  have q : note (Z.atSite i) j p ∈ line i j L := by
    rw [s,ite_eq_left m]
    exact List.mem_map.mpr ⟨_,e,rfl⟩
  exact (List.mem_filter.mp q).1

end GMP.Search.Guild

/-!
# Prefix and capacity bounds for a partially installed event
-/

namespace GMP.Search.Guild

open GMP.Cost hiding combine
open GMP.Queries.Digit Wire City Depot
open Wire.Locker (Ticket Tickets note)
open scoped Classical
open Street (Pair)

variable {a : Station} {Z Z' : State} {U : Signal → Prop} {s t h : Ticket}
  {u v : Signal} {i j c d g m n k : ℕ} {L L' R : List Ticket} {p q : Piece}
  {b b' : Wire.Site} {A : Tickets} {y : Batch}

def Prior (s t : Ticket) := time s < time t ∧ (old t → old s)

structure Ledger (k n : ℕ) (L : List Ticket) : Prop where
  size : ∀ g, (lane n L g).length ≤ k
  order : ∀ g, (lane n L g).Pairwise Prior
  bounds : ∀ ⦃t⦄, t ∈ L → row n t < n*n
  allowed : ∀ ⦃t⦄, t ∈ L → Mini.Allowed k (sample t)

theorem prior (b : Wire.Site) (j : ℕ) (m : p.time < q.time) :
    Prior (note b j p) (note b j q) := by
  refine ⟨m,?_⟩
  change Piece.age (b.tree.birth j) q = 1 → Piece.age (b.tree.birth j) p = 1
  simp [Piece.age]
  omega

theorem Ledger.full (s : Printed a Z L) (w : Stable a Z) (e : Chrono a Z) :
    Ledger a.g.slots (width a) L := by
  constructor
  · intro g
    by_cases t : (lane (width a) L g) = []
    · rw [t]; exact Nat.zero_le _
    obtain ⟨r,v⟩ := List.exists_mem_of_ne_nil _ t
    obtain ⟨p,rfl⟩ := in_lane.mp v
    have u := w.good _ (from_any s p).1
    rw [lane_cards s w p,cards,List.length_map]
    exact (u.small.room u.ready _).le
  · intro g
    by_cases t : (lane (width a) L g) = []
    · rw [t]; exact .nil
    obtain ⟨r,v⟩ := List.exists_mem_of_ne_nil _ t
    obtain ⟨p,rfl⟩ := in_lane.mp v
    rw [lane_cards s w p,cards,List.pairwise_map]
    exact ((e _ (from_any s p).1).filter _).imp (fun x => prior _ _ x)
  · exact fun _ p => Tray.addr_lt (fits s w p)
  intro t m
  obtain ⟨h,p,q,d⟩ := from_any s m
  rw [← d]
  exact (Small.legal (w.good _ h).ready q).2

theorem Ledger.before (e : Ledger k n R) (m : L <+: R) : Ledger k n L :=
  ⟨fun g => (lane_prefix n g m).sublist.length_le.trans (e.size g),
    fun g => (e.order g).sublist (lane_prefix n g m).sublist,
    fun _ h => e.bounds (m.mem h),fun _ h => e.allowed (m.mem h)⟩

theorem Ledger.compare (e : Ledger k n L) (x : Spot n L g i t)
    (y : Spot n L g j s) (b : i < j) : Prior t s := by
  obtain ⟨d,rfl⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨c,rfl⟩ := List.getElem?_eq_some_iff.mp y
  exact List.pairwise_iff_getElem.mp (e.order g) i j d c b

theorem Ledger.unique (e : Ledger k n L) (x : Spot n L g i t)
    (y : Spot n L g j s) (b : time t = time s) : i = j := by
  rcases lt_trichotomy i j with p|p|p
  · exact ((e.compare x y p).1.ne b).elim
  · exact p
  exact ((e.compare y x p).1.ne b.symm).elim

end GMP.Search.Guild

/-!
# Inherited clocks are the only old clocks reissued by a split
-/

namespace GMP.Search.Guild

open GMP.Cost hiding combine
open GMP.Queries.Digit Wire City Depot
open Wire.Locker (Ticket Tickets note)
open scoped Classical
open Street (Pair)

variable {a : Station} {Z Z' : State} {U : Signal → Prop} {s t h : Ticket}
  {u v : Signal} {i j c d g m n k : ℕ} {L L' R : List Ticket} {p q : Piece}
  {b b' : Wire.Site} {A : Tickets} {y : Batch}

theorem fixed_base (e : b.Prefix b') (f : b'.tree.Proper) (r : b.tree.node i)
    (h : 0 < b.tree.base i) : b'.tree.base i = b.tree.base i := by
  have z (j) (l : j < 5) : b'.tree.child i (b.tree.base i + j) := by
    obtain ⟨m,n⟩ := e.proper.child r h l
    exact (f.family _ _ (e.node r) (e.node m)).mp ((e.parent _ m.2).trans n)
  have x := z 0 (by decide)
  have y := z 4 (by decide)
  unfold Canopy.Tree.child at x y
  omega

theorem roll_back (e : b.Prefix b') (f : b'.tree.Proper) (r : b.tree.node i)
    (h : belongs b' i p) : belongs b i p := by
  refine ⟨r,(Frame.stays e r).mp h.2.1,?_⟩
  by_cases k : b.tree.base i = 0
  · exact .inl k
  have s := h.2.2
  have t := e.proper.bound _ r (Nat.pos_of_ne_zero k)
  rw [fixed_base e f r (Nat.pos_of_ne_zero k),e.birth _ (by omega : b.tree.base i < b.tree.count)] at s
  exact s

theorem old_note (e : b.Prefix b') (r : b.tree.node i) (p : Piece) :
    note b' i p = note b i p := by
  unfold note Piece.copy
  rw [e.site,e.board,e.film,e.birth _ r.2]

theorem different (e : Ledger k n (L++R)) (m : t ∈ R) : t ∉ L := by
  intro h
  have q := e.order (row n t)
  rw [lane_append,List.pairwise_append] at q
  exact lt_irrefl _ (q.2.2 t (in_lane.mpr ⟨h,rfl⟩) t (in_lane.mpr ⟨m,rfl⟩)).1

theorem earlier (z : Entry a u Z #[] #[] Z' A y)
    (h : Printed a Z L) (w : Printed a Z' (L++A.toList))
    (c : Chrono a Z') (v : t ∈ A.toList) (p : time t < u.time) : old t := by
  obtain ⟨m,e,b,d⟩ := from_any w (List.mem_append_right L v)
  have s := (archived.mp b).2
  have age : e.time < u.time := by rw [← d] at p; exact p
  have n : ¬(Z.atSite t.1.1).tree.node t.1.2 := by
    intro r
    have x := roll_back (z.extend _ m) (z.stable.good _ m).wired.good.tiling.proper r s
    have q := (archived.mp b).1
    rw [z.history _ m,List.mem_append] at q
    have l : e ∈ (Z.office t.1.1).z.history := by
      apply q.resolve_right
      split
      · intro mem
        rw [List.mem_singleton.mp mem] at age
        exact lt_irrefl _ age
      simp
    exact different (Ledger.full w z.stable c) v (by
      refine d ▸ ?_
      rw [old_note (z.extend _ m) r]
      exact printed h m (archived.mpr ⟨l,x⟩))
  have k := z.newRow _ m _ ⟨s.1,n⟩
  rw [← d]
  change Piece.age ((Z'.atSite t.1.1).tree.birth t.1.2) e = 1
  rw [k,Piece.age,ite_eq_left age]

end GMP.Search.Guild

/-!
# Local contacts on actual slot copies and historical sites coincide
-/

namespace GMP.Search.Guild

open GMP.Cost hiding combine
open GMP.Queries.Digit Wire City Depot
open Wire.Locker (Ticket Tickets note)
open scoped Classical
open Street (Pair)

variable {a : Station} {Z Z' : State} {U : Signal → Prop} {s t h : Ticket}
  {u v : Signal} {i j c d g m n k : ℕ} {L L' R : List Ticket} {p q : Piece}
  {b b' : Wire.Site} {A : Tickets} {y : Batch}

def Connect (n : ℕ) (L : List Ticket) (u v : Signal) :=
  ∃ s ∈ L, ∃ t ∈ L, Is s u ∧ Is t v ∧ row n s = row n t ∧
    Mini.edge (sample s) (sample t)

theorem provenance (w : Roster a Z U) (l : Printed a Z L) (m : s ∈ L)
    (e : U u) (k : Is s u) (r : s.1 = (i,j)) :
    i ≤ a.K ∧ a.visits u i ∧ a.signal i u ∈ archive (Z.office i).z j ∧
      note (Z.atSite i) j (a.signal i u) = s := by
  obtain ⟨b,p,x,h⟩ := from_line l m r
  obtain ⟨v,f,a',d⟩ := (w.listed _ b p).mp (archived.mp x).1
  have p₀ : Is s v := by rw [← h,← d]; exact Is.note ..
  obtain rfl := k.unique w e f p₀
  subst p
  exact ⟨b,a',x,h⟩

theorem on_row (w : Roster a Z U) (l : Printed a Z L)
    (e : U u) (f : U v) : Connect (width a) L u v ↔ Nearby a Z u v := by
  constructor
  · rintro ⟨s,m,t,n,p,q,d,h⟩
    obtain ⟨b,c,p',r⟩ := provenance w l m e p (i:=s.1.1) (j:=s.1.2) rfl
    obtain ⟨_,g,q',r'⟩ := provenance w l n f q (i:=s.1.1) (j:=s.1.2)
      (equal_rows l w.stable n m d.symm)
    refine ⟨_,b,c,g,s.1.2,p',q',?_⟩
    have z := (w.stable.good _ b).ready
    apply ((Small.legal z p').1.edge z.positive _ _).mp
    rw [← r,← r'] at h
    exact h
  rintro ⟨i,b,c,g,j,p',q',d⟩
  have z := (w.stable.good _ b).ready
  exact ⟨_,printed l b p',_,printed l b q',Is.note ..,Is.note ..,rfl,
    ((Small.legal z p').1.edge z.positive _ _).mpr d⟩

theorem remain (m : Connect n L u v) (q : L <+: R) : Connect n R u v := by
  obtain ⟨s,h,t,e,p⟩ := m
  exact ⟨s,q.mem h,t,q.mem e,p⟩

theorem old_old (e : old s) (m : old t) : ¬Mini.edge (sample s) (sample t) := by
  intro z
  exact z.2 ⟨0,by simp [Mini.Label,show Mini.inherited (sample s) = 1 from e],
    by simp [Mini.Label,show Mini.inherited (sample t) = 1 from m]⟩

end GMP.Search.Guild

