import FastLDMI.Forest.Formation

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # One child as a pair of coefficients

Coordinates are given in the original chart throughout. The first
coefficient is the position at the hub. The second multiplies the
primitive line. A nonzero empty coefficient is encoded by an
alternating entry between that pair of coordinates.
-/

def away (h : V) (v : V → K) (i : V) := if i = h then 0 else v i

def expand (h : V) (v : V → K) (s t : K) : V → K :=
  s • Star.unitVec K h + t • away h v

omit [Fintype V] in
@[simp] theorem expand_here (h : V) (v : V → K) (s t : K) :
    expand h v s t h = s := by simp [expand,away,Star.unitVec]

omit [Fintype V] in
theorem expand_away (v : V → K) (s t : K) (n : i ≠ h) :
    expand h v s t i = t * v i := by
  simp [expand,away,n]

theorem scalar (h : V) (v : V → K) (x : H V → K) :
    v ⬝ᵥ Y h x = v h * pos x h + away h v ⬝ᵥ mom x := by
  have z : v = v h • Star.unitVec K h + away h v := by
    ext j
    by_cases n : j = h
    · subst j; simp [Star.unitVec,away]
    simp [away,n]
  calc
    _ = (v h • Star.unitVec K h + away h v) ⬝ᵥ Y h x := congrArg (· ⬝ᵥ Y h x) z
    _ = _ := by
      rw [add_dotProduct,smul_dotProduct,Star.unit_dot,smul_eq_mul]
      congr 1
      · simp [Y,flat,bot,other,spot,pos]
      exact sum_congr rfl (fun j _ => by
        by_cases n : j = h
        · subst j; simp [away]
        simp [Y,flat,bot,other,spot,n,mom])

variable {x : H V → K} {v : V → K} {s t : K} {Q : Rep V K}

structure Leg (h : V) (v : V → K) (s t : K) (x : H V → K) : Prop where
  position : pos x = expand h v s t
  up : mom x h = v h * t
  down : away h v ⬝ᵥ mom x = -(v h * s)

namespace Leg

theorem here (w : Leg h v s t x) : pos x h = s := by rw [w.position,expand_here]

theorem line (w : Leg h v s t x) : X h x = t • v := by
  ext j
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases n : j = h
  · subst j; rw [X_here,w.up,mul_comm]
  rw [X_away _ _ _ n,w.position,expand_away _ _ _ n]

theorem vert (w : Leg h v s t x) : v ⬝ᵥ Y h x = 0 := by
  rw [scalar,w.down,w.here,add_neg_cancel]

theorem on (w : Leg h v s t x) (a : Plane Q) (b : Ray h v Q) : On Q x :=
  (b.on_iff a).mpr ⟨⟨t,w.line⟩,w.vert⟩

theorem exists_leg (a : Plane Q) (b : Ray h v Q) (n : On Q x) :
    ∃ s t, Leg h v s t x := by
  obtain ⟨⟨t,e⟩,u⟩ := (b.on_iff a).mp n
  refine ⟨pos x h,t,?_,?_,?_⟩
  · ext j
    by_cases h' : j = h
    · subst j; rw [expand_here]
    rw [expand_away _ _ _ h',← X_away h _ _ h',e,Pi.smul_apply,smul_eq_mul]
  · rw [← X_here,e,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [scalar] at u
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans u)

theorem zero (w : Leg h v s t x) (a : v ≠ 0) (e : x = 0) : s = 0 ∧ t = 0 := by
  subst x
  exact ⟨w.here.symm,(smul_eq_zero.mp w.line.symm).resolve_right a⟩

end Leg

end
end FastLDMI.DTree
