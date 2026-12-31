import NR53.PlainMemoPick
import NR53.PlainMemoName

/-! An old rank with an indexed parent can be advanced while preserving the invariant of the name table. -/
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
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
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

theorem named_cut (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (a : w.guide.active i₁) (c : ¬w.opening (w.parts.ofAxis i₁))
    (e : Output π x d) (h : w.Frozen d Q u)
    (r₀ : w.Memorized ρ base old) (p' : w.Indexed old pins) (h₀ : w.Names ρ (ρ i₁) u names)
    (s : w.Stops ρ Z₀ (ρ i₁) u b)
    (z : Reserve.degree Q (i₁.val+1) = 0)
    (l : w.stillLate (w.eligible ρ Z₀ (ρ i₁)) u i₁ = 0) :
    ∃ v k, w.OrdinaryStart i₁ u v k ∧ w.UsesMemo old pins names i₁ u v ∧ w.afterHubs.permits v.M i₁ ∧
      w.Stops ρ Z₀ (ρ i₁+1) (plain v i₁) (b+(k+1)) ∧ w.Frozen d Q (plain v i₁) ∧
      w.Names ρ (ρ i₁+1) (plain v i₁) (store names (i₁.val+2) u.next) := by
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  have p := (w.state_at g m V s).1
  obtain ⟨v,k,y,r₁,t,p₀,j,o⟩ := w.prepare_named g m f a c r₀ p' h₀ s p
  have q := t.good (w.lift_cut g m p s.done)
  obtain ⟨r,r',_⟩ := w.prefix_same y
  have n : ¬v.L.used i₁ := by rw [r];exact w.cut_unused a p
  have u₀ : ¬Heard w.afterData v.L v.order i₁ := by rw [r,r'];exact w.frozen_silent e h s a z
  have x₀ : Competent V v := ⟨q.frame,q.fresh⟩
  have y₀ := t.step (quiet_move x₀ (w.in_more a) p₀ n u₀)
  have t₀ := finish_plain n j o (w.frozen_clear e h a z (w.no_late f c p₀ y l))
  exact ⟨v,k,y,r₁,p₀,s.next y₀ t₀,w.frozen_more h y a,
    w.plain_names f a c y p (w.cut_window m p s.done) h₀ y₀⟩

/-! Holes in the old ranking are genuinely empty transitions. -/
def Hole (ρ : Fin n → ℕ) (N : ℕ) :=
  ∀ i, w.guide.active i → ρ i ≠ N

theorem hole_agree (t : w.Hole ρ N) :
    w.eligible ρ Z₀ (N+1) = w.eligible ρ Z₀ N := by
  refine Set.Subset.antisymm ?_ (w.eligible_grow (Nat.le_succ _))
  rintro i ⟨⟨j,a,b,h⟩,f⟩
  exact ⟨⟨j,a,lt_of_le_of_ne (Nat.le_of_lt_succ b) (t _ a),h⟩,
    fun x => lt_of_le_of_ne (Nat.le_of_lt_succ (f x)) (t _ x)⟩

theorem empty_cut (t : w.Hole ρ N) (s : w.Stops ρ Z₀ N u b) (h : w.Names ρ N u names) :
    w.Stops ρ Z₀ (N+1) u b ∧ w.Names ρ (N+1) u names := by
  refine ⟨s.next (t:=0) .nil (by rw [w.hole_agree t];exact s.done),
    h.absent,h.source,fun i a l => ?_⟩
  exact h.first i a (lt_of_le_of_ne (Nat.le_of_lt_succ l) (t i a))

/-! The membership and name effects of a block of default ranks are tracked with all preconditions of their individual steps. -/
section
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}

inductive Passed (ρ : Fin n → ℕ) (old pins : Mem ℕ) (N : ℕ)
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (names : Mem ℕ) :
    ℕ → Delayed.Desk F w.peel.Tops (Fin n) → Mem ℕ → Prop where
  | init : Passed ρ old pins N u names N u names
  | gap {B : ℕ} {v : Delayed.Desk F w.peel.Tops (Fin n)} {p : Mem ℕ} :
    Passed ρ old pins N u names B v p → w.Hole ρ B →
    Passed ρ old pins N u names (B+1) v p
  | one {i : Fin n} {v t : Delayed.Desk F w.peel.Tops (Fin n)} {p : Mem ℕ} {k : ℕ} :
    Passed ρ old pins N u names (ρ i) v p →
    w.guide.active i → ¬w.opening (w.parts.ofAxis i) →
    w.OrdinaryStart i v t k → w.UsesMemo old pins p i v t → w.afterHubs.permits t.M i →
    Passed ρ old pins N u names (ρ i + 1) (plain t i) (store p (i.val+2) v.next)

def Stretch (ρ : Fin n → ℕ) (N B : ℕ) :=
  univ.filter fun i => w.guide.active i ∧ N ≤ ρ i ∧ ρ i < B

def Clear (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) (Q : Reserve.Index)
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (N B : ℕ) :=
  ∀ i ∈ w.Stretch ρ N B, ¬w.opening (w.parts.ofAxis i) ∧
    Reserve.degree Q (i.val+1) = 0 ∧ w.stillLate (w.eligible ρ Z N) u i = 0

theorem span_le (h : w.Passed ρ old pins N u names B v₀ p₀) : N ≤ B := by
  induction h <;> omega

/-! Passes only shrink the sets watched on each side. The test for the whole interval is therefore read at its left endpoint. -/
theorem span_late (f : Function.Injective ρ) (h : w.Passed ρ old pins N u names B v₀ p₀)
    (i : Fin n) :
    w.stillLate (w.eligible ρ Z₀ B) v₀ i ≤ w.stillLate (w.eligible ρ Z₀ N) u i := by
  induction h with
  | init => exact le_rfl
  | gap _ e ih => rw [w.hole_agree e]; exact ih
  | one _ _ c y _ p ih =>
    exact (card_le_card (w.late_subset (Z₀:=Z₀) f c p y (!w.dye i))).trans ih

theorem stretch_sub (h : B ≤ T) : w.Stretch ρ N B ⊆ w.Stretch ρ N T := by
  intro i g
  obtain ⟨_,a,b,l⟩ := mem_filter.mp g
  exact mem_filter.mpr ⟨mem_univ _,a,b,l.trans_le h⟩

end

end NR53.Front.Look
