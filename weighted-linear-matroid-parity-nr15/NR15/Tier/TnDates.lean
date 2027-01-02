import NR15.Tier.TnFinal
import NR15.Tier.TnStamp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000

def joinAt (z : Agenda F) (goal : ℕ) :=
  if tracked z && localPair z then (tag z).1 else goal

def shearAt (z : Agenda F) (goal : ℕ) :=
  if sound z then contactTime (tag z) else goal

theorem ticket_iff (v : t < goal) :
    joinAt z goal = t ∨ shearAt z goal = t ↔ mark z t := by
  have a := v.ne'
  simp only [joinAt,shearAt,sound_iff,mark,Petal.signal, Bool.and_eq_true]
  split_ifs <;> tauto

def stamp (s : Series F) (goal i : ℕ) : ℤ :=
  if i < s.1 then joinAt (s.2 i).1 goal else shearAt (s.2 (i-s.1)).1 goal

def keys (s : Series F) (goal : ℕ) := tab 0 (2*s.1) (stamp s goal)
def timeline (s : Series F) (goal : ℕ) :=
  Clock.unique (2*s.1) (keys s goal)

theorem Coded.stamp (g : Coded n cards pairs s) (v : t < goal) :
    (∃ i < 2*s.1, (keys s goal i).toNat = t) ↔ Stamp cards t := by
  have a := g.width
  constructor
  · rintro ⟨i,u,y⟩
    rw [keys,tab_in _ _ u,Desk.stamp] at y
    split at y
    next h =>
      let k : Fin n := ⟨i,h.trans_eq a⟩
      rw [← show k.val = i from rfl,g.atIndex] at y
      exact ⟨k,(ticket_iff v).mp (.inl (by simpa using y))⟩
    next h =>
      let k : Fin n := ⟨i-s.1,by omega⟩
      rw [← show k.val = i-s.1 from rfl,g.atIndex] at y
      exact ⟨k,(ticket_iff v).mp (.inr (by simpa using y))⟩
  rintro ⟨k,u⟩
  have l := k.isLt.trans_eq a.symm
  rcases (ticket_iff v).mpr u with e|e
  · have j : k.val < 2*s.1 := by omega
    exact ⟨_,j,by simp [keys,tab_in _ _ j,Desk.stamp,l,g.atIndex,e]⟩
  have j : k.val+s.1 < 2*s.1 := by omega
  exact ⟨_,j,by simp [keys,tab_in _ _ j,Desk.stamp,g.atIndex,e]⟩

theorem Coded.dates (g : Coded n cards pairs s) (goal : ℕ) :
    Dates cards goal (Clock.count (timeline s goal)) (timeline s goal).2 := by
  have e := Clock.unique_ok (2*s.1) (keys s goal)
  refine ⟨e.start,?_,?_⟩
  · intro t m y
    obtain ⟨i,h,w⟩ := (e.occ t).mpr ((g.stamp m).mpr y)
    obtain ⟨a,b⟩ := e.at_entry h w
    rw [timeline,a,b,w]
    exact ⟨rfl,rfl⟩
  intro t m y
  exact e.missing (fun h => y ((g.stamp m).mp ((e.occ _).mp h)))

theorem timeline_le (s : Series F) (goal : ℕ) : (timeline s goal).1 ≤ 2*s.1 :=
  (Clock.unique_ok _ _).bound

theorem Coded.bound (g : Coded n cards pairs s) (goal : ℕ) :
    Clock.count (timeline s goal) goal ≤ 2*n := by
  rw [← g.width]
  exact ((Clock.unique_ok _ _).split _).bound.trans (timeline_le s _)

end NR15.Chamber.Desk

