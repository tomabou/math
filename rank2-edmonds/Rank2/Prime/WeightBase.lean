import Rank2.Prime.First
import Rank2.Prime.Half

/-! Removing the endpoint neighborhood of a pivot. Direct checks with one fixed vertex and one representative per column. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
namespace Weight
open scoped Classical
variable {v a b : Fin m} {r : Rule} {p : Fin m → Fin m}

def Eligible (W : Cells m K) (i j k : Fin m) := Far W i j ∧ Edge W i k ∧ Edge W j k

theorem Eligible.flip (h : Eligible W i j k) (hw : Standard W) : Eligible W j i k :=
  ⟨hw.sym h.1,h.2.2,h.2.1⟩

def Touch (r : Rule) (W : Cells m K) (v : Fin m) :=
  ∀ i k, ¬ r.Bad W i v k ∧ ¬ r.Bad W i k v

def Represents (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) :=
  ∀ ⦃i k⦄, Edge W i v → Edge W i k → Edge W (p k) v ∧ Edge W (p k) k

def Direct (r : Rule) (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) :=
  Touch r W v ∧ ∀ i k, ¬ r.Bad W i (p k) k

def Covers (r : Rule) (W : Cells m K) (v : Fin m) :=
  ∀ ⦃i j k⦄, Edge W i v → ¬r.Bad W i j k

def Valid (r : Rule) (W : Cells m K) (i j k : Fin m) :=
  match r with
  | .full => angle W i j k = 0
  | .unit => first W i j k = 0
  | .half => angle W i j k = 0 ∧ first W i j k = 0

theorem valid (h : Eligible W i j k) : ¬r.Bad W i j k ↔ Valid r W i j k := by
  cases r <;> simp [Rule.Bad,h.1,h.2.1,h.2.2,Valid]

theorem angle_swap : angle W i j k = angle W j i k := by
  unfold angle
  rw [add_comm]

theorem first_swap (h : Standard W) (e : Edge W i k) (g : Edge W j k)
    (ha : angle W i j k = 0) (hf : first W i j k = 0) : first W j i k = 0 := by
  rw [angle,gap,gap] at ha
  rw [first,h.reverse e,h.swap j k] at hf
  rw [first,h.reverse g,h.swap i k]
  linear_combination ha - hf

theorem unit_angle (hu : Unitized W) (hw : Standard W)
    (h : Eligible W i j k) : angle W i j k = 0 := by
  rw [angle,hu.off h.1,hu.off (hw.sym h.1),(hu.on h.2.1).1,(hu.on h.2.2).1,
    one_mul,hu.two]

theorem swap_valid (hw : Standard W) (hr : r.Assumes W) (h : Eligible W i j k)
    (ha : Valid r W i j k) : Valid r W j i k := by
  cases r
  · exact (angle_swap (W := W) (k := k)).trans (show angle W i j k = 0 from ha)
  · exact first_swap hw h.2.1 h.2.2 (unit_angle hr hw h) ha
  exact ⟨(angle_swap (W := W) (k := k)).trans ha.1,first_swap hw h.2.1 h.2.2 ha.1 ha.2⟩

theorem swap_bad (hw : Standard W) (hr : r.Assumes W)
    (h : r.Bad W i j k) : r.Bad W j i k := by
  have he : Eligible W i j k := ⟨h.1,h.2.1,h.2.2.1⟩
  by_contra hn
  exact (valid he).mpr (swap_valid hw hr (he.flip hw) ((valid (he.flip hw)).mp hn)) h

theorem Valid.neighbor (h : Touch r W v) (e : Eligible W i j k) (hj : j = v ∨ k = v) :
    Valid r W i j k := by
  apply (valid e).mp
  rcases hj with rfl|rfl
  · exact (h ..).1
  exact (h ..).2

end Weight

end Rank2.Prime
