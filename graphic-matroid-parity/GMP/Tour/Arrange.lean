import GMP.Tour.Axis

/-!
# Bidirectional translation directories
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode

variable {a : Points} {rev : Bool} {L bits x i j : ℕ} {ids : Array ℕ} {p : Table}
  {f g : ℕ → ℕ}

namespace Axis

theorem origin (h : Axis a rev L ids p) (hi : i < a.size) :
    start p i = (point a rev (load ids i)).1 := by
  rw [start,h.entry _ hi,(makeTile_spec ..).1]

theorem target (h : Axis a rev L ids p) (hi : i < a.size) :
    Tour.target p i = (point a rev (load ids i)).2 := by
  rw [Tour.target,h.entry _ hi,(makeTile_spec ..).1]

theorem length (h : Axis a rev L ids p) (hi : i < a.size) :
    len p i = limit L p i - start p i := by
  rw [len,h.entry _ hi,(makeTile_spec ..).1,limit,h.size,h.origin hi]
  by_cases next : i+1 < a.size
  · rw [ite_eq_left next,ite_eq_left next,h.origin next]
  rw [ite_eq_right next,ite_eq_right next]

theorem mark (h : Axis a rev L ids p) : Mark p x ↔ Present a rev x := by
  constructor
  · rintro ⟨i,hi,eq⟩
    rw [h.size] at hi
    exact ⟨_,h.order.bound hi,(h.origin hi).symm.trans eq⟩
  · rintro ⟨i,hi,eq⟩
    obtain ⟨j,hj,same⟩ := h.order.onto hi
    refine ⟨j,hj.trans_eq h.size.symm,?_⟩
    rw [h.origin hj,same,eq]

theorem le (h : Axis a rev L ids p) (le : i ≤ j) (hj : j < a.size) :
    start p i ≤ start p j := by
  rw [h.origin (le.trans_lt hj),h.origin hj]
  have sorted := h.order.le le hj
  rwa [axisKey_eq,axisKey_eq] at sorted

theorem translates (h : Axis a rev L ids p) (s : Samples L f a rev) :
    Translates L f p := by
  constructor
  · exact s.nonempty.trans_eq h.size.symm
  · obtain ⟨j,hj,zero⟩ := h.mark.mpr s.origin
    have bound := h.le (Nat.zero_le j) (hj.trans_eq h.size)
    omega
  · intro i hi
    rw [h.size] at hi
    rw [h.origin hi]
    exact s.bound _ (h.order.bound hi)
  · exact fun _ _ le hj => h.le le (hj.trans_eq h.size)
  · intro i hi
    rw [h.size] at hi
    rw [h.target hi,h.origin hi]
    exact s.value _ (h.order.bound hi)
  · exact fun _ hi => h.length (hi.trans_eq h.size)
  exact fun _ lt miss => s.smooth _ lt (fun mk => miss (h.mark.mpr mk))

end Axis

theorem arrange_spec (perm : Perm L f g) (samples : Samples L f a false)
    (small : L ≤ 2^bits) :
    let z := arrange a L bits
    Movement L f g z.1 ∧ z.1.1.size = a.size ∧
    (∀ x, Mark z.1.1 x ↔ Present a false x) ∧
    z.2 ≤ 24+66*a.size+bits*(84+84*a.size) := by
  obtain ⟨⟨ix,fwd⟩,c₁⟩ := axis_spec samples small
  obtain ⟨⟨iy,bwd⟩,c₂⟩ := axis_spec (samples.reverse perm) small
  refine ⟨⟨perm,fwd.translates samples,bwd.translates (samples.reverse perm),
    fwd.size.trans bwd.size.symm,?_⟩,fwd.size,fun _ => fwd.mark,?_⟩
  · intro x hx
    exact fwd.mark.trans ((samples.pair_iff perm hx).trans bwd.mark.symm)
  · simp only [arrange,Cost.bind,Cost.size,ret]
    rw [show 84+84*a.size = (42+42*a.size)+(42+42*a.size) by omega,Nat.mul_add bits]
    omega

end GMP.Tour
