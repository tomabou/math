import WLMI.SetupHeight.Stopped

/-! # Charging a deterministic preparation and an interrupted continuation -/
noncomputable section
namespace WLMI.Setup
open History Twin BodyHeight WeightBits PivotBits.TraceCheck LV
variable {X Y Z : Type} {k t u m : ℕ}

open History.Journal in
theorem watched_bind (j : Journal X) (g : X → Journal Y)
    (ht : t ≤ m) (e : Event) (h : e ∈ (watch t (Journal.bind j g)).events) :
    e ∈ j.events ∨ e ∈ (watch m (g j.erase.eval.1)).events := by
  induction j generalizing t with
  | done x =>
    right
    change e ∈ (watch t (g x)).events at h
    change e ∈ (watch m (g x)).events
    generalize g x = i at h ⊢
    induction i generalizing t m with
    | done => cases t <;> cases h
    | tick a f ih =>
      cases t
      · cases h
      cases m
      · omega
      cases a
      · exact ih () (by omega) h
      · simp only [watch,pay,events,List.mem_cons] at h ⊢
        exact h.imp_right (ih () (by omega))
  | tick a f ih =>
    cases t
    · cases h
    cases a
    · exact ih () (by omega) h
    · simp only [Journal.bind,watch,pay,events,List.mem_cons] at h ⊢
      rcases h with he|hh
      · exact .inl (.inl he)
      exact (ih () (by omega) hh).imp_left Or.inr

theorem alarm_events (c : Twin.Tree) (x : V) :
    ev (.alarm t c) x = (Journal.watch t (observe c x)).events := by
  unfold ev
  rw [observe,ev_delay,events_bind,Journal.events,List.append_nil]

theorem alarm_seq {a b : Twin.Tree} {x : V} (h : OK k a x)
    (j : OK k (.alarm t b) (out a x)) : OK k (.alarm t (.seq a b)) x := by
  intro e he
  rw [alarm_events,observe] at he
  rcases watched_bind _ _ (le_refl t) e he with h₁|h₂
  · exact h _ h₁
  exact j _ ((alarm_events b (out a x)).symm ▸ h₂)

end WLMI.Setup
