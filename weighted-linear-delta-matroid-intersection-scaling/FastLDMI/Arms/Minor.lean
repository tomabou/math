import FastLDMI.Arms.Cross

/-! # The alternating rank-one splitting formula for two probes

The representative is only defined up to nonzero scale. Non-vanishing,
span and leading order do not require an orientation of the two sides.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {B : Matrix V V K}
  {s t : Finset V} {f g u v x y : V → K}

def wedge (u x y : V → K) := (u ⬝ᵥ x) • y + (-(u ⬝ᵥ y)) • x

omit [DecidableEq V] in
theorem wedge_dot (u v x y : V → K) :
    v ⬝ᵥ wedge u x y = (u ⬝ᵥ x) * (v ⬝ᵥ y) - (u ⬝ᵥ y) * (v ⬝ᵥ x) := by
  rw [wedge,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,neg_mul,sub_eq_add_neg]

omit [DecidableEq V] in
theorem wedge_flip (u v x y : V → K) :
    u ⬝ᵥ wedge v x y = -(v ⬝ᵥ wedge u x y) := by
  rw [wedge_dot,wedge_dot];ring

omit [DecidableEq V] in
theorem wedge_ne (mx : Null B s x) (my : Null B s y)
    (q : ∀ c d : K, c • y + d • x = 0 → c = 0 ∧ d = 0)
    (a : separated B s u v) (n : x ≠ 0) :
    v ⬝ᵥ wedge u x y ≠ 0 := by
  intro h
  have z : wedge u x y = 0 := by
    refine a _ (null_linear my mx _ _) ?_ h
    rw [wedge_dot]; ring
  have w : wedge v x y = 0 := by
    refine a _ (null_linear my mx _ _) ?_ ?_
    · rw [wedge_flip,h,neg_zero]
    rw [wedge_dot];ring
  exact n (a _ mx (q _ _ z).1 (q _ _ w).1)

omit [DecidableEq V] in
theorem wedge_injective (x y : V → K) {c d : K}
    (m : v ⬝ᵥ wedge u x y ≠ 0)
    (e : u ⬝ᵥ (c • x + d • y) = 0) (h : v ⬝ᵥ (c • x + d • y) = 0) :
    c = 0 ∧ d = 0 := by
  rw [wedge_dot] at m
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at e h
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_right m
    linear_combination (v ⬝ᵥ y) * e - (u ⬝ᵥ y) * h
  · refine (mul_eq_zero.mp ?_).resolve_right m
    linear_combination (u ⬝ᵥ x) * h - (v ⬝ᵥ x) * e

namespace Cross
variable (a : Cross B s t f g) (p : Broken B s) (q : Broken B t)
include a p

theorem system (h : KernelTest B (s ∪ t) u v)
    (mx : Arms.flat B s f x) (my : Arms.flat B t g y)
    (nx : x ≠ 0) (ny : y ≠ 0) : v ⬝ᵥ wedge u x y ≠ 0 :=
  wedge_ne (a.left p.alt mx) (a.right my)
    (fun _ _ => disjoint_coeff a.disjoint.symm my.1.1 mx.1.1 ny nx) (tested h) nx

include q

theorem used (h : KernelTest B (s ∪ t) u v) : echo B s f ≠ 0 := by
  obtain ⟨x,mx,nx⟩ := p.pole f
  obtain ⟨y,my,ny⟩ := q.pole g
  let r := (v ⬝ᵥ y) • u + (-(u ⬝ᵥ y)) • v
  have e (z : V → K) : r ⬝ᵥ z = v ⬝ᵥ wedge u z y := by
    rw [wedge_dot]
    simp only [r,add_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  have k : KernelTest B s f r := by
    rw [p.test]
    intro z n l w
    by_contra nz
    exact a.system p h ⟨n,l⟩ my nz ny ((e z).symm.trans w)
  intro z
  exact (p.signal _ _).mp k (by rw [z,dotProduct_zero])

theorem used_right (h : KernelTest B (s ∪ t) u v) : echo B t g ≠ 0 :=
  (a.swap p.alt).used q p (by rw [union_comm]; exact h)

theorem factor :
    KernelTest B (s ∪ t) u v ↔
      v ⬝ᵥ wedge u (echo B s f) (echo B t g) ≠ 0 := by
  refine ⟨fun h => a.system p h (p.flat _) (q.flat _) (a.used p q h)
    (a.used_right p q h),?_⟩
  intro m
  have x : echo B s f ≠ 0 := by
    intro z; exact m (by rw [wedge_dot,z,dotProduct_zero,dotProduct_zero,zero_mul,mul_zero,sub_zero])
  have y : echo B t g ≠ 0 := by
    intro z; exact m (by rw [wedge_dot,z,dotProduct_zero,dotProduct_zero,zero_mul,mul_zero,sub_zero])
  rw [(a.broken p q).test]
  intro z b e h
  obtain ⟨c,d,rfl⟩ := a.split p q x y b
  obtain ⟨rfl,rfl⟩ := wedge_injective _ _ m e h
  simp

theorem signal (u : V → K) :
    Signal B (s ∪ t) u (wedge u (echo B s f) (echo B t g)) :=
  fun _ => a.factor p q

end Cross
end FastLDMI.Arms
