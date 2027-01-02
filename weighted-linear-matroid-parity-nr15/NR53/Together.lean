import NR53.Direction

/-! Direct union for the static scan. All endpoints of a batch of
nonzero contacts to one direction are in a common true component.
The earlier entry can be retained. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  (M : Table F H I) (a : H) (d : I → Prop) (k : H)

def hit := d (M k).pin
def fromCell := if hit M d k then a else k
def merge := if hit M d k then { M a with wide := True } else M k

variable {M a d k} {l : H}

section
omit [Field F] [Fintype I] [DecidableEq I]
theorem merge_congr (e : M k = M l) : merge M a d k = merge M a d l := by
  have u : hit M d k ↔ hit M d l := by simp only [hit,e]
  by_cases p : hit M d k
  · rw [merge,merge,ite_eq_left p,ite_eq_left (u.mp p)]
  · rw [merge,merge,ite_eq_right p,ite_eq_right (mt u.mpr p),e]

theorem merge_time : (merge M a d k).time = (M (fromCell M a d k)).time := by
  unfold merge fromCell; split <;> rfl

theorem merge_entry : (merge M a d k).entry = (M (fromCell M a d k)).entry := by
  unfold merge fromCell; split <;> rfl

end

structure Compatible (E : R.Resolution) (M : Table F H I) (a : H) (d : I → Prop) : Prop where
  valid : Board E M
  left : (M a).live
  retained : hit M d a
  known : ∀ {k}, hit M d k → (M k).live
  earlier : ∀ {k}, hit M d k → (M a).time ≤ (M k).time
  joins : ∀ {k}, hit M d k → E.together k a
  active : E.full a

namespace Compatible
variable (m : Compatible E M a d)
include m

theorem origin (k : H) : E.together k (fromCell M a d k) := by
  rw [fromCell]
  split
  next h => exact m.joins h
  · exact E.eqv.refl _

theorem live (k : H) : (merge M a d k).live ↔ (M k).live := by
  rw [merge]
  split
  next h => exact ⟨fun _ => m.known h,fun _ => m.left⟩
  · rfl

theorem le (k : H) : (merge M a d k).time ≤ (M k).time := by
  rw [merge]
  split
  next h => exact m.earlier h
  · exact le_rfl

theorem first (k : H) (i : I) (h : (merge M a d k).live) (b : E.full k)
    (u : E.row k i ≠ 0) :
    (merge M a d (R.ofAxis i)).live ∧
    (merge M a d (R.ofAxis i)).time ≤ (merge M a d k).time ∧
    E.proportional k (merge M a d (R.ofAxis i)).entry := by
  have f (l : H) (t : E.together k l) (p : (merge M a d l).live) :
      (M (R.ofAxis i)).live ∧ (M (R.ofAxis i)).time ≤ (merge M a d l).time ∧
        E.proportional k (M (R.ofAxis i)).entry := by
    have q := E.eqv.trans t (m.origin l)
    rw [Cell.live,merge_time] at p
    obtain ⟨x,y,z⟩ := m.valid.first _ i p ((E.same q).mp b) (by rwa [← E.agree q])
    exact ⟨x,by rwa [merge_time],E.prop_change (E.eqv.symm q) z⟩
  obtain ⟨x,y,z⟩ := f k (E.eqv.refl _) h
  have p := (m.live _).mpr x
  have q := (f _ (E.atom u) p).2.1
  refine ⟨p,(m.le _).trans y,?_⟩
  have eq := le_antisymm (m.le _) q
  rw [merge_time] at eq
  rw [merge_entry,m.valid.equal _ _ eq]
  exact z

end Compatible
end NR53.Skew.Hubs
