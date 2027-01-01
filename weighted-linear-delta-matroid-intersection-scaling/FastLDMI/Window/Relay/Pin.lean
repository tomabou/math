import FastLDMI.Window.Relay.Results

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {r₀ : Option V → ℕ}
variable {J : Dates V} {e₁ : Bank V K}

structure Pin (D : Data V K) (s : State V K) (h : V) : Prop where
  hub : D.hub h = h
  pin : s.mode h = .pin

namespace Pin
variable (a : Pin D s h) (v : s.Closed M)
include a v

theorem tag_iff (j : V) : s.tag j = s.tag h ↔ D.hub j = h := by
  refine ⟨fun t => ?_,fun t => by rw [← v.valid.shape.star j,t]⟩
  have x := (State.has_tag t).1.trans a.pin
  rw [← v.valid.shape.alone x,t,v.valid.shape.alone a.pin,a.hub]

theorem key : 0 < s.stamp h := v.ready (Or.inl ⟨a.pin,a.hub⟩)

theorem only (j : V) (k : D.hub j = h) (b : 0 < s.stamp j) : j = h :=
  (v.valid.pin_side b ((State.has_tag ((a.tag_iff v j).mpr k)).1.trans a.pin)).1.symm.trans k

theorem dormant (j : V) (k : j ∈ (family D.hub h).erase h) :
    ¬ 0 < s.stamp j :=
  fun u => (mem_erase.mp k).1 (a.only v j (family_mem.mp (mem_erase.mp k).2) u)

theorem unaltered (g : V → ℕ) (m : ℕ) :
    schedule s g m (some h) = dilate m (s.stamp h) := by
  classical
  have n : ¬extra s (some h) := fun e => by
    have k := (inserted v e).1
    rw [a.pin] at k
    contradiction
  simp only [schedule,if_neg n]

theorem cut (y : Interval D s g h b₀) (m : ℕ) :
    dilate m b₀.cut < schedule s g m (some h) := by
  rw [a.unaltered v]
  exact dilate_mono _ (y.before h (family_mem.mpr a.hub) (a.key v))

end Pin

theorem Saved.restore (s₀ : Saved D E s g m w h b₀) (a : Pin D s h) (v : s.Closed M)
    (p : Function.Injective g) (l : ∀ i, g i < m) (k : Interval D s g h (w h))
    (x : applicable s D E (schedule s g m) b₀.cut ((family D.hub h).erase h)) :
    Gold (schedule s g m) b₀.cut (Trace.row E) ((family D.hub h).erase h) g b₀.hit := by
  obtain ⟨u,y,z⟩ := s₀.hit a.hub a.pin
  rw [s₀.cut,if_pos ⟨a.hub,a.pin⟩] at x y ⊢
  rw [z]
  exact compatible v (schedule_ok v l) p x
    (Interval.arms k v.valid (a.key v) a.pin) y

end Relay

end
end FastLDMI.Gliding
