import NR53.SparseMeterFull
import NR53.SparseDeskWitness

/-! Collect nonoverlapping calls from an arbitrary subset of stops. The index map is injective even when one half of the schedule is discarded. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Front Alarm Held.Online
namespace Cruise
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {a : Track F}
variable {p : Alarm.Relay.Scan F} {c j : ℕ} {S : I → Track F} {k : I → ℕ}
open Front.Pulse.Journal
variable {b : Stream.Stamp} {B : I → Stream.Stamp}
open Held.Online.Sweep Held.Online.Flex Held.Online.Flex.Mass
open Alarm.Pilot (fetch message)
variable {Q : Sweep.Tape F} {s t l r i w m n : ℕ} {δ : ℝ} {J : Issuer F}
  {P : I → ℕ} {T : I → ℝ}

section
variable {L : Finset ℕ}

theorem segments (v : ℕ → ℕ) (f : ℕ → ℝ)
    (b : ∀ i ∈ L, v i+w ≤ m)
    (h : ∀ i j, i < j → v i+w ≤ v j) :
    ∃ R ⊆ Finset.range m, R.card = L.card*w ∧
      ∑ i ∈ L, partSum f (v i) w = ∑ j ∈ R, f j := by
  let g := fun y : ℕ × ℕ => v y.1 + y.2
  have a : Set.InjOn g ↑(L ×ˢ Finset.range w) := by
    rintro ⟨i,r⟩ e ⟨j,s⟩ q y
    have z : r < w := mem_range.mp (mem_product.mp e).2
    have p : s < w := mem_range.mp (mem_product.mp q).2
    change v i+r = v j+s at y
    have u : i = j := by
      rcases lt_trichotomy i j with x|x|x
      · have := h i j x;omega
      · exact x
      · have := h j i x;omega
    subst j
    exact Prod.ext rfl (Nat.add_left_cancel y)
  refine ⟨(L ×ˢ Finset.range w).image g,?_,?_,?_⟩
  · intro x q
    obtain ⟨⟨i,y⟩,l,rfl⟩ := mem_image.mp q
    obtain ⟨u,v₀⟩ := mem_product.mp l
    exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp v₀) _).trans_le (b i u))
  · rw [card_image_of_injOn a,card_product,card_range]
  rw [sum_image a,sum_product]
  rfl

theorem spread (i j : ℕ) (h : i < j) :
    a.pos i+a.length ≤ a.pos j ∧ a.middle i+a.length ≤ a.middle j := by
  have e := edge (m:=a.top) (n:=a.wide) h
  exact ⟨e.le,Nat.add_le_add_right e.le _⟩

/-! Consume the complete notification block only for specified stops. Deferred queue work from the skipped blocks remains in the bound. -/

end

/-! A Boolean property of the event trace. Any valid anchored clock gives this same decision, and a successful test always leaves another stop. -/
def test (a : Track F) (p : Relay.Scan F) (j : ℕ) :=
  proceed a p j (Stream.beginAt (a.states j))

def misses (a : Track F) (p : Relay.Scan F) (j : ℕ) :=
  if test a p j then 0 else 1

/-! Count all failed continuation tests by the pulse potential, and all stops by the finer capacity potential, on one and the same trace. -/
section
open Skew Skew.Hubs Bands
open Phys.Reader.Collect
variable {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {W : H → Wedge.FamilyOut F (Fin a.wide)}
  {z : Cabinet F}
variable (e : Relay.Performs p c) (u : a.Sound)

include e u in
theorem remaining (q : Look R z W) (o : Ordered a.wide z) (b₀ : z = a.states j)
    (f : j+l ≤ a.stops) :
    (∑ i ∈ Finset.range l, misses a p (j+i)) ≤ q.pulseBase+1 ∧
    l ≤ q.capacity+1 := by
  classical
  induction l generalizing U H D R W z j with
  | zero => simp
  | succ l ih =>
    subst z
    rw [sum_range_succ']
    simp only [Nat.add_zero,← Nat.add_assoc,show ∀ i, j+i+1 = j+1+i by intros;omega]
    cases l with
    | zero =>
      rw [sum_range_zero,zero_add]
      unfold misses
      split <;> omega
    | succ l =>
      have g : j+1 < a.stops := by omega
      have h : 0 < leftTime (a.states (j+1)) := positive_steps u.script _ g
      rw [state_next] at h
      obtain ⟨v⟩ := q.next.inspect h
      obtain ⟨r,d⟩ := ih v (o.hop q) (state_next a j).symm (by omega)
      have t := q.capacity_lt v o
      have k := (q.pulseBase_step v).1
      have y : misses a p j + v.pulseBase ≤ q.pulseBase := by
        by_cases x : v.pulseBase = q.pulseBase
        · have a₁ : test a p j = true :=
            admitted q v u e (by omega) (Stream.initially (a.states j)) x h
          rw [misses,ite_eq_left a₁,zero_add];exact k
        unfold misses
        split <;> omega
      omega

def initialMass (a : Track F) := Phys.Reader.Collect.mass a.wide (Phys.Roll.layer a.start)
def resets (a : Track F) (p : Relay.Scan F) :=
  (Finset.range a.stops).filter (fun i => test a p i ≠ true)

include e u in
theorem totals :
    (resets a p).card ≤ 2*initialMass a+7*a.wide+1 ∧
    a.stops ≤ 2*initialMass a + a.wide*(16*a.top+23)+1 := by
  by_cases h : a.stops = 0
  · simp [resets,h]
  obtain ⟨U,H,s,D,R,W,⟨q⟩⟩ := covers u (Nat.pos_of_ne_zero h)
  obtain ⟨b,f⟩ := remaining e u q u.order (j:=0) rfl (l:=a.stops) (by omega)
  have y : (resets a p).card = ∑ i ∈ Finset.range a.stops, misses a p (0+i) := by
    simp only [resets,Finset.card_filter,misses,zero_add,ite_not]
  rw [y]
  exact ⟨b.trans (Nat.succ_le_succ q.pulseBase_le),f.trans (Nat.succ_le_succ q.capacity_le)⟩

end

/-! Both an unsuccessful stop and its successor may need their complete board and alarm intervals. Include the initial stop as well. -/

def durationLimit (a : Track F) := 2*initialMass a + a.wide*(16*a.top+23)+1

theorem test_tally (u : a.Sound) (e : Relay.Performs p c) : a.stops ≤ durationLimit a :=
  (totals e u).2

end Cruise

end NR53.Phys.Uncut.Timeline.Track
