import GMP.Time.Search.GuildPairs

/-!
# Checked row contents, levels and ownership of the two roles
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

structure Order (b m k n : ℕ) (L : List Ticket) : Prop extends Ledger k n L where
  tight : ∀ ⦃t⦄, t ∈ L → (lane n L (row n t)).length < k
  raw : ∀ ⦃t⦄, t ∈ L → key t < m
  low : ∀ ⦃t⦄, t ∈ L → 2*level t < m
  exact : ∀ ⦃t⦄, t ∈ L → level t = Relay.height b (key t)
  same : ∀ ⦃t s⦄, t ∈ L → s ∈ L → key t ≠ 0 → key t = key s → time t = time s

def directs (v : Bool) (t s : Ticket) :=
  if v then Mini.edge (sample s) (sample t) else Mini.edge (sample t) (sample s)

def role (v : Bool) (t : Ticket) : Bool := src t != v
def target (v : Bool) (t : Ticket) := key t = 0 ∧ role v t = true

structure Code (k n g : ℕ) (v : Bool) (L : List Ticket) (q : Card) : Prop where
  size : q.b.k = k
  used : q.b.n = (lane n L g).length
  side : q.b.up = v
  entry : ∀ ⦃i t⦄, Spot n L g i t → q.b.z i = sample t
  name : ∀ ⦃i t⦄, Spot n L g i t → q.name i = Guild.name t
  high : ∀ ⦃i⦄, q.b.high i → ∃ t, Spot n L g i t ∧ key t ≠ 0 ∧ role v t = true
  low : ∀ ⦃i⦄, q.b.low i → ∃ t, Spot n L g i t ∧ key t ≠ 0 ∧ role v t = false

theorem Order.before (o : Order b m k n R) (p : L <+: R) : Order b m k n L :=
  ⟨o.toLedger.before p,fun _ t => (lane_prefix _ _ p).sublist.length_le.trans_lt
    (o.tight (p.mem t)),fun _ t => o.raw (p.mem t),fun _ t => o.low (p.mem t),
    fun _ t => o.exact (p.mem t),fun _ _ t s => o.same (p.mem t) (p.mem s)⟩

theorem Order.one (o : Order b m k n L) (e : Spot n L g i s) (h : Spot n L g j t)
    (p : key s ≠ 0) (z : key s = key t) : i = j :=
  o.unique e h (o.same e.mem.1 h.mem.1 p z)

theorem only (e : Spot n L g i s) (h : Spot n L g i t) : s = t :=
  Option.some.inj (e.symm.trans h)

theorem Code.lt (c : Code k n g v L q) (e : Spot n L g i t) : i < q.b.n :=
  c.used.symm ▸ e.lt

theorem Code.slot (c : Code k n g v L q) (h : i < q.b.n) : ∃ t, Spot n L g i t := by
  rw [c.used] at h
  exact ⟨_,List.getElem?_eq_getElem h⟩

theorem Code.index (c : Code k n g v L q) (e : Spot n L g i t) :
    q.b.index i = key t := congrArg Mini.key (c.entry e)

theorem Code.height (c : Code k n g v L q) (e : Spot n L g i t) :
    q.b.height i = level t := congrArg Mini.level (c.entry e)

end GMP.Search.Stall

/-!
# The physical rows meet the double-minimum priority hypotheses
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

theorem Code.levelled (c : Code k n g v L q) (o : Order b m k n L)
    (w : i < q.b.n) : q.b.height i = Relay.height b (q.b.index i) := by
  obtain ⟨t,e⟩ := c.slot w
  rw [c.height e,c.index e,o.exact e.mem.1]

theorem Code.monotone (c : Code k n g v L q) (o : Order b m k n L)
    (w : i < q.b.n) (z : j < q.b.n) (l : q.b.index i ≤ q.b.index j) :
    q.b.height i ≤ q.b.height j := by
  rw [c.levelled o w,c.levelled o z]
  exact Relay.height_mono b l

theorem Code.valid (c : Code k n g v L q) (o : Order b m k n L) :
    Orbit.Good q.b := by
  refine ⟨?_,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [c.used,c.size]
    exact o.size g
  · exact fun e h => c.monotone o (q.b.in_range e).1 (q.b.in_range h).1
  · exact fun e h => c.monotone o (q.b.in_range e).2 (q.b.in_range h).2
  · intro i j x y e h d
    obtain ⟨s,l,t,_⟩ := c.high e.1
    obtain ⟨r,u,_⟩ := c.high h.1
    rw [c.index l,c.index u] at d
    exact o.one l u t d
  · intro i j x y e h d
    obtain ⟨s,l,t,_⟩ := c.low e.2.1
    obtain ⟨r,u,_⟩ := c.low h.2.1
    rw [c.index l,c.index u] at d
    exact o.one l u t d
  intro i e h
  obtain ⟨s,l,_,z⟩ := c.high e
  obtain ⟨t,u,_,w⟩ := c.low h
  rw [only l u,w] at z
  contradiction

theorem Code.adjacent (c : Code k n g v L q) (e : Spot n L g i s)
    (h : Spot n L g j t) : directedAt q.b i j ↔ directs v s t := by
  have a := c.lt e
  have b := c.lt h
  unfold directedAt Mini.flipR directs
  rw [c.side]
  split <;> simp [Mini.tr,Mini.relate,a,b,c.entry e,c.entry h]

theorem Code.edges (c : Code k n g v L q) (e : Spot n L g i s)
    (h : Spot n L g j t) :
    q.b.edges i j ↔ q.b.high i ∧ q.b.low j ∧ directs v s t ∧ level t < level s := by
  change _ ∧ _ ∧ directedAt q.b i j ∧ j < q.b.n ∧ i < q.b.n ∧
    q.b.height j < q.b.height i ↔ _
  rw [c.adjacent e h,c.height e,c.height h,and_iff_right (c.lt e),and_iff_right (c.lt h)]

theorem no_touch (v : Bool) (p : old s) (l : old t) : ¬directs v s t := by
  unfold directs
  split
  · exact old_old l p
  exact old_old p l

end GMP.Search.Stall

/-!
# Turning on a dormant physical slot
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

theorem Code.turn (c : Code k n g v L q) (e : Spot n L g i t)
    (r : key t ≠ 0) (m : role v t = w) : Code k n g v L (q.openAt w i) := by
  cases w
  · refine ⟨c.size,c.used,c.side,c.entry,c.name,c.high,?_⟩
    rintro j (h|rfl)
    · exact c.low h
    exact ⟨_,e,r,m⟩
  refine ⟨c.size,c.used,c.side,c.entry,c.name,?_,c.low⟩
  rintro j (h|rfl)
  · exact c.high h
  exact ⟨_,e,r,m⟩

theorem Code.light (c : Code k n g v L q) (o : Order b m k n L)
    (e : Spot n L g i t) (r : key t ≠ 0) (u : role v t = w)
    (off : ¬Orbit.liveSlot q.b i)
    (f : w = false → (∀ j, q.b.low j → q.b.index j < q.b.index i) ∨
      ∀ j l, ¬q.b.edges j l) : Light q w i :=
  ⟨off,(c.turn e r u).valid o,c.lt e,f⟩

theorem Code.first (c : Code k n g v L q) (o : Order b m k n L)
    (e : Spot n L g i t) (r : key t ≠ 0) (u : role v t = true)
    (off : ¬Orbit.liveSlot q.b i) (f : x < key t)
    (y : ∀ ⦃j s⦄, Spot n L g j s → q.b.low j → directs v t s → level s < level t →
      d ≤ level t + level s) :
    NewHigh (q.atTime d) i x := by
  have z := c.turn e r u
  have a : Code k n g v L (q.atTime d) := ⟨c.size,c.used,c.side,c.entry,c.name,c.high,c.low⟩
  refine ⟨a.light o e r u off (fun h => nomatch h),?_,?_⟩
  · change x < q.b.index i
    rwa [c.index e]
  intro j k
  have h : (q.openAt true i).b.edges i j := k
  obtain ⟨s,m⟩ := c.slot (show j < q.b.n from ((q.openAt true i).b.in_range h).2)
  obtain ⟨_,l,t,d'⟩ := (z.edges e m).mp h
  change d ≤ q.b.height i + q.b.height j
  rw [c.height e,c.height m]
  exact y m l t d'

theorem Code.later (c : Code k n g v L q) (o : Order b m k n L)
    (e : Spot n L g i t) (r : key t ≠ 0) (u : role v t = false)
    (off : ¬Orbit.liveSlot q.b i)
    (f : (∀ j, q.b.low j → q.b.index j < q.b.index i) ∨ ∀ j l, ¬q.b.edges j l)
    (y : ∀ ⦃j s⦄, Spot n L g j s → q.b.high j → directs v s t → level t < level s →
      d < level s + level t) :
    FreshLamp q d false i := by
  have z := c.turn e r u
  refine ⟨c.light o e r u off (fun _ => f),?_⟩
  intro j l h w
  have r : l = i := h.2.1.resolve_left (fun a => w ⟨h.1,a,h.2.2⟩)
  subst l
  obtain ⟨s,m⟩ := c.slot (show j < q.b.n from ((q.openAt false i).b.in_range h).1)
  obtain ⟨a,_,t,d'⟩ := (z.edges m e).mp h
  change d < q.b.height j + q.b.height i
  rw [c.height e,c.height m]
  exact y m a t d'

end GMP.Search.Stall

/-!
# Installing one dormant ticket without changing earlier samples
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

theorem lane_add (n : ℕ) (L : List Ticket) (t : Ticket) :
    lane n (L++[t]) (row n t) = lane n L (row n t) ++ [t] := by
  rw [lane_append]
  simp [lane]

theorem lane_other (L : List Ticket) (e : g ≠ row n t) :
    lane n (L++[t]) g = lane n L g := by
  rw [lane_append]
  simp [lane,Ne.symm e]

theorem Code.site (c : Code k n g v L q) (e : g = row n t) :
    Spot n (L++[t]) g q.b.n t := by
  subst g
  unfold Spot
  rw [lane_add,c.used,List.getElem?_append_right le_rfl]
  simp

theorem Code.cases (c : Code k n g v L q) (e : g = row n t)
    (m : Spot n (L++[t]) g i s) :
    Spot n L g i s ∨ i = q.b.n ∧ s = t := by
  subst g
  unfold Spot at *
  rw [lane_add] at m
  by_cases p : i < q.b.n
  · rw [c.used] at p
    exact .inl (by rwa [List.getElem?_append_left p] at m)
  have a := List.getElem?_eq_some_iff.mp m
  have b := a.choose
  rw [List.length_append,List.length_singleton,← c.used] at b
  have r : i = q.b.n := by omega
  subst i
  rw [c.used,List.getElem?_append_right le_rfl] at m
  simp at m
  exact .inr ⟨rfl,m.symm⟩

theorem Code.append (c : Code k n g v L q) (e : g = row n t) :
    Code k n g v (L++[t]) (q.more (Guild.name t) (sample t)) := by
  refine ⟨c.size,?_,c.side,?_,?_,?_,?_⟩
  · change q.b.n+1 = _
    subst g
    rw [lane_add,List.length_append,c.used]
    rfl
  · intro i s m
    rcases c.cases e m with h|⟨rfl,rfl⟩
    · change Mini.entered q.b.z q.b.n (sample t) i = _
      rw [Mini.entered,ite_eq_right (c.lt h).ne,c.entry h]
    simp [Card.more,Mini.entered]
  · intro i s m
    rcases c.cases e m with h|⟨rfl,rfl⟩
    · change Mini.append q.name q.b.n (Guild.name t) i = _
      rw [Mini.append,ite_eq_right (c.lt h).ne,c.name h]
    simp [Card.more,Mini.append]
  · intro i p
    obtain ⟨s,h,d⟩ := c.high p
    exact ⟨s,h.append _,d⟩
  intro i p
  obtain ⟨s,h,d⟩ := c.low p
  exact ⟨s,h.append _,d⟩

theorem Code.off (c : Code k n g v L q) (t : Ticket) :
    ¬Orbit.liveSlot (q.more (Guild.name t) (sample t)).b q.b.n := by
  rintro (h|h)
  · obtain ⟨_,w,_⟩ := c.high h
    exact lt_irrefl _ (c.lt w)
  obtain ⟨_,w,_⟩ := c.low h
  exact lt_irrefl _ (c.lt w)

end GMP.Search.Stall

/-!
# Conditions for turning on inherited slots in arbitrary order
-/

namespace GMP.Search.Stall

open GMP.Cost hiding combine
open GMP.Queries.Digit Mini.Local Desk Docket Guild
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

theorem older (c : Code k n g v L q) (o : Order b m k n (L++[t]))
    (e : g = row n t) (u : old t) (m : Spot n L g i s) : old s :=
  (o.compare (m.append _) (c.site e) (c.lt m)).2 u

theorem current (c : Code k n g v L q) (o : Order b m k n (L++[t]))
    (e : g = row n t) (u : old t) (m : Spot n (L++[t]) g i s) : old s := by
  rcases c.cases e m with h|⟨_,rfl⟩
  · exact older c o e u h
  exact u

theorem Code.dark (c : Code k n g v L q) (w : ∀ ⦃i s⦄, Spot n L g i s → old s) :
    ∀ i j, ¬q.b.edges i j := by
  intro i j h
  obtain ⟨s,x,_⟩ := c.high h.1
  obtain ⟨t,y,_⟩ := c.low h.2.1
  exact no_touch v (w x) (w y) ((c.edges x y).mp h).2.2.1

theorem inherited (c : Code k n g v L q) (o : Order b m k n (L++[t]))
    (e : g = row n t) (u : old t) (r : key t ≠ 0) (z : role v t = false) :
    FreshLamp (q.more (name t) (sample t)) d false q.b.n := by
  have a := c.append e
  have h : ∀ ⦃i s⦄, Spot n (L++[t]) g i s → old s := fun _ _ w => current c o e u w
  exact a.later o (c.site e) r z (c.off t) (.inr (a.dark h))
    (fun _ _ m _ p => (no_touch v (h m) u p).elim)

theorem high (c : Code k n g v L q) (o : Order b m k n (L++[t]))
    (e : g = row n t) (r : key t ≠ 0) (z : role v t = true)
    (l : ∀ ⦃i s⦄, Spot n L g i s → q.b.low i → directs v t s → level s < level t →
      d < level t + level s) :
    FreshLamp (q.more (name t) (sample t)) d true q.b.n := by
  have a := c.append e
  have m := c.site e
  refine ⟨a.light o m r z (c.off t) (fun h => nomatch h),?_⟩
  intro i j h w
  have f : i = q.b.n := h.1.resolve_left (fun p => w ⟨p,h.2⟩)
  subst i
  obtain ⟨s,k,_⟩ := c.low h.2.1
  have p := k.append [t]
  obtain ⟨_,b,t',d'⟩ := ((a.turn m r z).edges m p).mp h
  change d < (q.more (name t) (sample t)).b.height q.b.n +
    (q.more (name t) (sample t)).b.height j
  rw [a.height m,a.height p]
  exact l k b t' d'

end GMP.Search.Stall

