import GMP.Time.Search.Low

/-!
# Forward propagation and the first directed contact

The delayed turn of the arc, including both of its label tests, is
determined from registers written at most once. We prove that the
required turn is never missed on the relevant prefix of the path.
-/

namespace GMP.Search.Network

open Position

variable {V : Type*} {D : Network V} {H : D.History} {stop : Turn} (L : Low H stop)

/-- Local rules for the high register. A source is marked at birth.
An incoming event puts its high mark at a relay unless an event no
later than this one has already put a high mark there. -/
structure High where
  mark : V → Option Position
  date : V → Turn
  legal : ∀ {v x}, mark v = some x → D.From x v
  start : ∀ {x u}, D.source x u → H.born u ≤ stop →
    mark u = some x ∧ date u = H.born u
  write : ∀ {u v x y}, D.arc u v → mark v = some x → L.mark v = some y →
    date v = turn x y
  receive : ∀ {u v w x y}, D.arc u v → D.arc v w →
    mark u = some x → L.mark v = some y → level y < level x →
    H.inserted u v ≤ turn x y → date u ≤ turn x y → L.date v ≤ turn x y →
    turn x y ≤ stop → ∃ z, mark v = some z ∧ date v ≤ turn x y

namespace High

variable {L} (R : High L) {u v w : V} {x y : Position}

/-- A candidate emitted on the indicated arc. The three availability
tests are exactly the tests for the turn still being in the future or
currently draining when the last of the three writes takes place. -/
structure Emit (u v : V) (x y : Position) : Prop where
  arc : D.arc u v
  high : R.mark u = some x
  low : L.mark v = some y
  side : level y < level x
  inserted : H.inserted u v ≤ turn x y
  raised : R.date u ≤ turn x y
  active : L.date v ≤ turn x y
  due : turn x y ≤ stop

def Candidate (x y : Position) := ∃ u v, R.Emit u v x y

variable {R}

theorem Emit.unique {a b : Position} (e : R.Emit u v x y) (f : R.Emit u v a b) :
    x = a ∧ y = b :=
  ⟨Option.some.inj (e.high.symm.trans f.high),Option.some.inj (e.low.symm.trans f.low)⟩

theorem Emit.assigned (e : R.Emit u v x y) : D.Assigned x y :=
  ⟨v,.step (R.legal e.high) e.arc,L.seen e.low⟩

theorem Candidate.assigned (e : R.Candidate x y) : D.Assigned x y := by
  obtain ⟨_,_,h⟩ := e
  exact h.assigned

/-- At a relay with minimum reaching source x, the earlier high mark
permitted by the receive rule must be x itself. -/
theorem Emit.written (e : R.Emit u v x y) (out : D.arc v w)
    (min : ∀ z, D.From z v → x ≤ z) :
    R.mark v = some x ∧ R.date v ≤ turn x y := by
  obtain ⟨z,hz,ht⟩ := R.receive e.arc out e.high e.low e.side e.inserted
    e.raised e.active e.due
  have early : turn z y ≤ turn x y := (R.write e.arc hz e.low).symm.le.trans ht
  have eq := le_antisymm (min z (R.legal hz)) ((turn_strictMono_left y).le_iff_le.mp early)
  exact ⟨eq.symm ▸ hz,ht⟩

variable (R)

/-- Whenever x is the least reaching source, its high mark has arrived
by the turn for *any* reachable lower sink. The induction may replace
that sink by a still lower one, and thus asks the predecessor for a
mark at an earlier turn. -/
theorem by_turn (a : D.From x u) (e : D.arc u v) (b : D.To v y)
    (min : ∀ z, D.From z u → x ≤ z)
    (hi : level y < level x) (due : turn x y ≤ stop) :
    R.mark u = some x ∧ R.date u ≤ turn x y := by
  induction a generalizing v y with
  | start h =>
    have t := H.vertex_ready (.start h) (.step e b) hi
    have s := R.start h (t.trans due)
    exact ⟨s.1,s.2.le.trans t⟩
  | @step p u a f ih =>
    obtain ⟨z,hz,le,t⟩ := L.for_turn (.step a f) (.step e b) hi due
    have side := lt_of_le_of_lt (level_mono le) hi
    have early := turn_mono_right x le
    have last := early.trans due
    have seen := L.seen hz
    have prev := ih f seen (fun z h => min z (.step h f)) side last
    have event : R.Emit p u x z :=
      ⟨f,prev.1,hz,side,H.arc_ready a f seen side,prev.2,t,last⟩
    have written := event.written e min
    exact ⟨written.1,written.2.trans early⟩

/-- At the transition from a minimum source to a minimum sink the
scheduled event is precisely the desired pair. Its head may already
have a permanently different high mark. -/
theorem transition (a : D.From x u) (e : D.arc u v) (b : D.To v y)
    (left : ∀ z, D.From z u → x ≤ z) (right : ∀ z, D.To v z → y ≤ z)
    (hi : level y < level x) (due : turn x y ≤ stop) : R.Emit u v x y := by
  have prev := R.by_turn a e b left hi due
  obtain ⟨z,mz,le,dt⟩ := L.for_turn (.step a e) b hi due
  have eq := le_antisymm le (right z (L.seen mz))
  subst z
  exact ⟨e,prev.1,mz,hi,H.arc_ready a e b hi,prev.2,dt,due⟩

variable {B : Type*} {G : Contacts B}

/-- Walk the route backwards, stopping as soon as the preceding
vertex still has x as its minimum source. -/
private theorem first_before (first : G.First x y)
    (physical : ∀ ⦃a b⦄, D.Assigned a b → G.edge a b)
    (a : D.From x u) (e : D.arc u v) (b : D.To v y)
    (right : ∀ z, D.To v z → y ≤ z)
    (hi : level y < level x) (due : turn x y ≤ stop) : R.Candidate x y := by
  induction a generalizing v with
  | start h =>
    exact ⟨_,_,R.transition (.start h) e b
      (fun _ hz => (hz.source h).le) right hi due⟩
  | @step p u a f ih =>
    have leftOrRight := first.biclique (X := fun z => D.From z u) (Y := D.To u)
      (.step a f) (.step e b) (fun ha hb => physical ⟨u,ha,hb⟩)
    rcases leftOrRight with left | low
    · exact ⟨_,_,R.transition (.step a f) e b left right hi due⟩
    · exact ih f (.step e b) low

/-- Every first external directed contact is emitted in time. Only
one orientation is needed here, since the caller makes the side with
the higher level the source side. -/
theorem first (h : G.First x y) (physical : ∀ ⦃a b⦄, D.Assigned a b → G.edge a b)
    (ha : D.Assigned x y) (hi : level y < level x) (due : turn x y ≤ stop) :
    R.Candidate x y := by
  obtain ⟨u,a,b⟩ := ha
  obtain ⟨v,p,hp,hv⟩ := b.path
  have reach : D.From x v := by
    clear b
    induction hp with
    | nil => exact a
    | cons e _ ih => exact ih (.step a e) hv
  cases reach with
  | start src => exact (D.disjoint src hv).elim
  | step prev e =>
    exact R.first_before h physical prev e (.stop hv)
      (fun _ hz => (hz.sink hv).le) hi due

end High
end GMP.Search.Network
