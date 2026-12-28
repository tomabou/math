import GMP.Near.Respond.Ask
import GMP.Near.Partition.Budget

/-!
# A common constant for all near-partition estimates
-/

namespace GMP.Near

open GMP.Cluster GMP.Near.Partition

theorem Layout.enlarge {h d b t M : ℕ} {g : Graph}
    (a : Near.Layout g M h b) (high : h ≤ d) (small : b ≤ t) : Near.Layout g M d t := by
  obtain ⟨p,le,dec⟩ := a.height
  refine ⟨a.size,a.flags,a.null,a.indices,?_,a.targets,p,fun i hi => (le i hi).trans high,dec⟩
  intro u ok yes
  obtain ⟨empty,c⟩ := a.direct u ok yes
  exact ⟨empty,c.trans small⟩

structure Bounds (f : Bool) (k A B C : ℕ) : Prop where
  height : 8100 ≤ C
  small : smallFactor f k ≤ C
  volume : graphFactor k ≤ C
  slots : slotFactor f k ≤ C
  setup : A*billFactor f k ≤ C
  size : Respond.factor f k*9 ≤ C
  ask : B*9 ≤ C

theorem bounds (f : Bool) (k A B : ℕ) : ∃ C, Bounds f k A B C := by
  refine ⟨8100+smallFactor f k+graphFactor k+slotFactor f k+A*billFactor f k+
    Respond.factor f k*9+B*9,?_⟩
  constructor <;> omega

variable {k A B C price : ℕ} {f : Bool} {z : Both k} {g : Graph}

theorem Bounds.layout (b : Bounds f k A B C) (h : PhysicalGraph f z g) :
    Near.Layout g z.1.1.M (C*Near.width z.1.1.1.1.1) (C*z.1.1.1.1.2.2.2) := by
  have e : z.y.H = Rake.rounds z.1.1.1.1.1 := h.data.height
  refine h.layout.enlarge ?_ ?_
  · rw [e]
    exact (height_bound _).trans (Nat.mul_le_mul_right _ b.height)
  rw [h.data.bounds.2.2.2]
  exact Nat.mul_le_mul_right _ b.small

theorem Bounds.count (b : Bounds f k A B C) (h : PhysicalGraph f z g) :
    Near.count g ≤ C*(z.1.1.R+mass z/z.1.1.1.1.2.2.2+1)*z.1.1.1.1.2.2.1^2 := by
  rw [h.model.count_eq,← h.data.bounds.2.2.2,← h.data.bounds.2.2.1]
  exact h.data.volume.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b.volume))

theorem Bounds.records (b : Bounds f k A B C) (h : PhysicalGraph f z g) :
    g.2.2.size ≤ C*z.1.1.M*Near.width z.1.1.1.1.1 := by
  rw [h.slots.size,Nat.mul_assoc]
  exact h.data.slots.trans (Nat.mul_le_mul_right _ b.slots)

theorem Bounds.build (b : Bounds f k A B C) (h : PhysicalGraph f z g)
    (cost : price ≤ A*bill f z) :
    price ≤ C*(z.1.1.1.1.1+mass z+Near.count g+z.1.1.R+1) := by
  have bound := cost.trans (Nat.mul_le_mul_left A h.data.bill_bound)
  rw [← Nat.mul_assoc] at bound
  rw [h.model.count_eq]
  exact bound.trans (Nat.mul_le_mul_right _ b.setup)

theorem Bounds.query (b : Bounds f k A B C) (h : PhysicalGraph f z g)
    {t : Reply} (size : t.size = Respond.factor f k*(z.x.H+1))
    (cost : price ≤ B*(z.x.H+1)) :
    t.size ≤ C*Near.width z.1.1.1.1.1 ∧ price ≤ C*Near.width z.1.1.1.1.1 := by
  rw [h.data.height] at size cost
  rw [size]
  have a := Nat.mul_le_mul_left (Respond.factor f k) (rounds_bound z.1.1.1.1.1)
  have c := Nat.mul_le_mul_left B (rounds_bound z.1.1.1.1.1)
  rw [← Nat.mul_assoc] at a c
  exact ⟨a.trans (Nat.mul_le_mul_right _ b.size),
    cost.trans (c.trans (Nat.mul_le_mul_right _ b.ask))⟩

end GMP.Near
