import NR53.SilentCursorNext
import NR53.MergeStopHot

/-! A live old level-two group is wide. Its only unavailable passive coordinate is its old pivot, so there is no possible narrow entrance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}

def HotFixed (u v : Delayed.Desk F w.peel.Tops (Fin n)) :=
  ∀ i : Fin n, w.guide.stage.level i = 2 → (v.M (w.afterHubs.ofAxis i)).wide →
      (u.M (w.afterHubs.ofAxis i)).wide

theorem hot_live (s : Delayed.Good V L w.fixedOld u)
    (hot : w.guide.stage.level i₁ = 2) (p : (u.M (w.afterHubs.ofAxis i₁)).live) :
    (u.M (w.afterHubs.ofAxis i₁)).wide := by
  let k := w.afterHubs.ofAxis i₁
  by_contra b
  have z : w.afterHubs.ofAxis (u.M k).pin = k := s.frame.alone k b
  have l : w.guide.stage.pin (u.M k).pin = w.guide.stage.pin i₁ :=
    congrArg Subtype.val (w.parent_of_child z)
  have h : w.guide.stage.level (u.M k).pin = 2 := by
    rw [← w.guide.stage.common (u.M k).pin,l,w.guide.stage.common,hot]
  have q : w.afterHubs.hub k = w.guide.stage.pin i₁ := (Released.kept w.peel (w.closed _ hot)).1
  have v : w.guide.stage.pin (u.M k).pin = (u.M k).pin := by
    by_contra x
    exact (s.zone.pin _ p).2 ⟨h,(w.guide.falling _).mp (.inl ⟨h,x⟩)⟩
  exact s.frame.distinct _ p b (q.trans (l.symm.trans v))

theorem hot_has_rank (s : Delayed.Good V (w.eligible ρ Z₀ N) w.fixedOld u)
    (p : (u.M (w.afterHubs.ofAxis i₁)).wide) :
    ∃ j, w.guide.active j ∧ ρ j < N ∧ w.parts.ofAxis j = w.parts.ofAxis i₁ := by
  obtain ⟨j,a,l,h⟩ := (s.zone.hub _ (s.frame.touched _ p)).1
  exact ⟨j,a,l,h.trans (w.hub_part i₁)⟩

/-! If a previously hot group is wide at the end of a surviving rank, it was already wide at the beginning of its inner loop. -/
theorem hot_on_entry (z : w.Survived a₀ man d β ρ Z₀ names i₁ V S T₁ f₂ f₃ u v₀ v₃ b k₂ k t j j₂ f₁)
    (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀) (f : Function.Injective ρ)
    (a : ¬w.opening (w.parts.ofAxis i₁))
    (q : w.Stops ρ Z₀ (ρ i₁) u b) : w.HotFixed v₀ v₃ := by
  have y := z.first.good (w.lift_cut g m (w.state_at g m V q).1 q.done)
  intro i h r
  apply w.hot_live y h
  obtain ⟨l,act,d,e⟩ := w.hot_has_rank z.rest.state.now.good r
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ d) with s|s
  · have u₀ : (u.M (w.afterHubs.ofAxis i)).live := by
      by_contra t
      exact w.cut_dead g m q _ (w.closed _ h) t ⟨l,act,s,e⟩
    rwa [w.cell_kept a z.start i (.inl u₀)]
  have l₀ := f s
  subst l
  rw [w.same_child a e.symm]
  exact z.issued.1

end NR53.Front.Look
