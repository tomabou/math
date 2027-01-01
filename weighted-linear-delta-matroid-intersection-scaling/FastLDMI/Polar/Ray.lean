import FastLDMI.Polar.Test

/-!
# The leading plane on the upper end of a positive edge

The flat projection is a line. A linear test succeeds exactly when it
is nonzero on this line. Only one price occurs in its support.
-/
open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R : Rep V K} {J : Finset V} {u : H V → K} {v r : V → K}
  {h i j : V} {A : Matrix V V K} {q : V → ℤ}

structure Ray (h : V) (v : V → K) (P : Rep V K) : Prop where
  ne : v ≠ 0
  line : On P (put (flat h) v 0)
  narrow : ∀ u, On P u → ∃ t : K, X h u = t • v

namespace Ray
variable (a : Ray h v P)
include a

theorem tests : Tests P h r ↔ r ⬝ᵥ v ≠ 0 := by
  constructor
  · intro t z
    have g := t _ a.line (bot_put ..) (by rw [X,top_put,z])
    exact a.ne (by rw [← top_put (flat h) v 0,g,top_zero])
  · intro z u x b w
    obtain ⟨t,g⟩ := a.narrow _ x
    rw [g,dotProduct_smul,smul_eq_mul] at w
    apply pair_xy h _ _ _ b
    rw [g,(mul_eq_zero.mp w).resolve_right z,zero_smul]
    rfl

theorem same (e : Same P R) : Ray h v R :=
  ⟨a.ne,(e.on_iff _).mp a.line,fun _ x => a.narrow _ ((e.on_iff _).mpr x)⟩

theorem perpendicular (p : Plane P) (x : On P u) : v ⬝ᵥ Y h u = 0 := by
  have t := on_polar p a.line x h
  rw [show X h (put (flat h) v 0) = v from top_put ..,
    show Y h (put (flat h) v 0) = 0 from bot_put ..,dotProduct_zero,add_zero] at t
  exact t

end Ray

def Centered (i : V) (A : Matrix V V K) := ∀ j ≠ i, ∀ k ≠ i, A j k = 0

theorem Centered.ray (g : Centered i A) (a : Alt A) (e : Single h J i) :
    Ray h (stem i A) (graph J A) := by
  refine ⟨stem_ne _ a,stem_on e a,?_⟩
  rintro _ ⟨v,rfl⟩
  refine ⟨v i,?_⟩
  rw [graph_vec]
  let y := put J v (A *ᵥ v)
  ext j
  by_cases t : j = i
  · subst j
    have r := e.top_at y i
    rw [if_pos rfl] at r
    rw [← r,Pi.smul_apply,stem_cell,a.diag,if_pos rfl,add_zero,smul_eq_mul,mul_one]
    exact congrFun (top_put ..) _
  · have r := e.bot_at y j
    rw [if_neg t] at r
    rw [← r,Pi.smul_apply,stem_cell,if_neg (Ne.symm t),zero_add,smul_eq_mul,mul_comm]
    unfold y
    rw [bot_put,mulVec,dotProduct,sum_eq_single i]
    · intro k _ d; rw [g _ t k d,zero_mul]
    · simp

theorem stem_price (e : Single h J i) (q : V → ℤ) (A : Matrix V V K)
    (x : stem i (tight (scale q J) A) j ≠ 0) :
    scale q (flat h) j = scale q (flat h) i := by
  by_cases n : j = i
  · rw [n]
  rw [stem_cell,if_neg (Ne.symm n),zero_add,tight_apply,e.price q j,e.price q i,
    if_neg n,if_pos rfl] at x
  split at x; omega; contradiction

end
end FastLDMI.Polar
