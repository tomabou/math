import FastLDMI.Ground.Inverse

/-! # The basis just above all leaves -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Ground
open Polar Arbor Unroll Replay
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {D : Finset V} {x : Stripe V K}
  {L M : Matrix V V K} {i j : V} {e : U → V}

def turn (D : Finset V) (L : Matrix V V K) :=
  Matrix.of fun i j => if i ∈ D then L⁻¹ j i else L i j

def low (p : V → V) (D : Finset V) (x : Stripe V K) (N A : Matrix V V K) : Stripe V K :=
  ⟨x.m,flipPrice x.q D, fun i => if p i = i then .point else .pair N A⟩

def bottom (P Q : Input V K) (D : Finset V) (x : Stripe V K) (L : Matrix V V K) :=
  low P.mate D x (turn D L) (Table.inBasis (turn D L) (-Q.mat))

structure Leaves (P Q : Input V K) (D : Finset V) (x : Stripe V K) (L : Matrix V V K) :
    Prop where
  swap : Switch P Q D
  valid : Valid P D x L
  finished : Bottom x

namespace Leaves
variable (v : Leaves P Q D x L)
include v

omit [Fintype V] in
theorem tiny : Small P.mate x.m := small v.valid v.finished

theorem unit : IsUnit L.det := v.valid.unit v.swap.old

omit [Fintype V] in
theorem same (b : group x i j) : j ∈ D ↔ i ∈ D := by
  rcases (v.tiny.part _ _).mp b with rfl|rfl
  · rfl
  exact v.swap.paired i

theorem block : LocalTo x.m (turn D L) := by
  intro i j n
  simp only [turn,of_apply] at n
  split at n
  · exact (v.valid.block.inv n).symm
  exact v.valid.block n

theorem restrict (a : Span (group x i) e) :
    (turn D L).submatrix e e = Polar.switch (partOf e D) (L.submatrix e e) := by
  have h : partOf e D = ∅ ↔ i ∉ D := by
    constructor
    · intro u y
      obtain ⟨z,t⟩ := a.fill i rfl
      have b : z ∈ partOf e D := partOf_mem.mpr (t.symm ▸ y)
      rw [u] at b; exact notMem_empty _ b
    intro u; ext j
    simp only [partOf_mem,v.same (a.mem j),u,notMem_empty]
  rw [Polar.switch,(v.valid.block.border (x.m i)).sub_inv a v.unit]
  ext j k
  by_cases z : i ∈ D
  · rw [if_neg (mt h.mp (not_not.mpr z))]
    exact if_pos ((v.same (a.mem j)).mpr z)
  rw [if_pos (h.mpr z)]
  exact if_neg (mt (v.same (a.mem j)).mp z)

theorem invertible : IsUnit (turn D L).det := by
  classical
  apply v.block.unit
  intro h
  by_cases a : ∃ i, x.m i = h
  · obtain ⟨i,rfl⟩ := a
    have t : Span (group x i) (Subtype.val : Part x.m (x.m i) → V) := Span.subtype _
    unfold piece
    rw [v.restrict t]
    exact switch_unit ((v.valid.block.border (x.m i)).unit t v.unit) _
  rw [unit_iff]; exact fun _ _ => funext fun j => (a ⟨j.val,j.property⟩).elim

theorem exposure (a : Span (group x i) e) :
    (Table.inBasis (turn D L) (-Q.mat)).submatrix e e =
      Table.inBasis ((turn D L).submatrix e e) (-(Q.mat.submatrix e e)) :=
  (v.block.border (x.m i)).sub_basis a v.invertible _

theorem point (a : P.mate i = i) (t : L i i = 1) : turn D L i i = 1 := by
  have h := v.tiny.row v.valid.block L⁻¹ i i
  rw [mul_nonsing_inv _ v.unit,one_apply_eq,if_pos a,t,one_mul,add_zero] at h
  simp [turn,← h,t]

theorem start : Match P Q D x (bottom P Q D x L) L (turn D L) := by
  refine ⟨v.valid.fixed,fun _ _ => Iff.rfl,v.block,?_⟩
  intro i
  have h := v.valid.real i
  generalize e : x.nodes (x.m i) = w at h
  cases h with
  | fork => exact (v.finished _ _ _ _ _ e).elim
  | point p =>
    simp only [bottom,low,if_pos p.fixed]
    exact Stamp.point v.swap p (v.point p.fixed p.read) rfl
  | @pair _ _ _ _ R J p =>
    simp only [bottom,low,if_neg (p.no_fixed p.hub)]
    exact LeafChange.stamp v.swap p ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,
      fun {_} _ _ {_} a => v.restrict a,fun {_} _ _ {_} a => v.exposure a⟩

end Leaves
end
end FastLDMI.Ground
