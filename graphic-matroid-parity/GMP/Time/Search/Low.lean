import GMP.Time.Search.Network

/-!
# Backward propagation of the low mark

The local first-write rules suffice on a prefix of the search. A mark
arriving at an already written vertex is compared to the date and key
of the existing mark. Using both dates and keys handles a new relay
born with several already active outgoing arcs.
-/

namespace GMP.Search.Network

open Position

variable {V : Type*} {D : Network V} (H : D.History) (stop : Turn)

/-- Local rules at sinks and arcs. The second coordinate of a write
orders activations on one day, and also orders the choices when a
relay is initialized in reverse topological order. -/
structure Low where
  mark : V → Option Position
  date : V → Turn
  legal : ∀ {u y}, mark u = some y → D.To u y ∧
    max (H.born u) (activation y) ≤ date u
  activate : ∀ {v y}, D.sink y v → activation y ≤ stop →
    mark v = some y ∧ date v ≤ activation y
  backward : ∀ {u v y}, D.arc u v → mark v = some y →
    max (H.inserted u v) (date v) ≤ stop →
    ∃ z, mark u = some z ∧ toLex (date u, z) ≤ toLex (max (H.inserted u v) (date v), y)

namespace Low

variable {H stop} (L : Low H stop) {u v : V} {x y : Position}

theorem seen (m : L.mark u = some y) : D.To u y := (L.legal m).1

/-- A mark arrived from every suffix in time, or a mark at least as
early was already present. If the relay was born after the activation,
both dates may coincide with that birth. -/
theorem backward_path (a : D.From x u) (b : D.To u y)
    (ready : max (H.born u) (activation y) ≤ stop) :
    ∃ z, L.mark u = some z ∧ z ≤ y ∧ L.date u ≤ max (H.born u) (activation y) := by
  induction b with
  | stop hy =>
    have hz := L.activate hy ((le_max_right _ _).trans ready)
    exact ⟨_,hz.1,le_rfl,hz.2.trans (le_max_right _ _)⟩
  | @step u v y e b ih =>
    have low := H.low_ready b
    have inserted := (H.arc_old a e b).trans (max_le (le_max_left _ _) (low.trans (le_max_right _ _)))
    have child := (le_max_right _ _).trans ((H.endpoints e).trans inserted)
    have dt : max (H.born v) (activation y) ≤ max (H.born u) (activation y) :=
      max_le child (le_max_right _ _)
    obtain ⟨z,mz,zy,tz⟩ := ih (.step a e) (dt.trans ready)
    have d := max_le inserted (tz.trans dt)
    obtain ⟨w,mw,hw⟩ := L.backward e mz (d.trans ready)
    have key := Prod.Lex.toLex_le_toLex.mp hw
    refine ⟨w,mw,?_,(Prod.Lex.monotone_fst _ _ hw).trans d⟩
    rcases key with lt | ⟨_,le⟩
    · have earlier := lt_of_lt_of_le lt d
      have bounds := (L.legal mw).2
      have late : activation w < activation y := by
        have nd := (le_max_left _ _).trans bounds
        have lt := (lt_max_iff.mp earlier).resolve_left nd.not_gt
        exact lt_of_le_of_lt ((le_max_right _ _).trans bounds) lt
      exact (lt_of_not_ge (fun h => late.not_ge (activation_mono h))).le
    · exact le.trans zy

/-- A low witness sufficient to schedule the event on an incoming
arc. Its own date may be earlier than the date of the given target. -/
theorem for_turn (a : D.From x u) (b : D.To u y) (hi : level y < level x)
    (last : turn x y ≤ stop) :
    ∃ z, L.mark u = some z ∧ z ≤ y ∧ L.date u ≤ turn x z := by
  have due := max_le (H.vertex_ready a b hi) (activation_le_turn hi)
  obtain ⟨z,mz,zy,_⟩ := L.backward_path a b (due.trans last)
  have hz := L.seen mz
  have side := lt_of_le_of_lt (level_mono zy) hi
  have zdue := max_le (H.vertex_ready a hz side) (activation_le_turn side)
  obtain ⟨w,mw,_,time⟩ := L.backward_path a hz
    (zdue.trans ((turn_mono_right x zy).trans last))
  exact ⟨z,mz,zy,time.trans zdue⟩

end Low
end GMP.Search.Network
