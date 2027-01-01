import FastLDMI.Bundle.Filter

/-!
# Eliminate every child but one

A single transverse example yields a witness in the fixed context.
Polarization against it will detect all replacements at the chosen child.
-/

open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar.Bundle
variable {V I K : Type} [Field K] [Fintype V] [DecidableEq I]
  {g : V → I} {P Q : Family g K} {E : Rep V K} {i : I} {x y : H V → K}

structure Rest (P : Family g K) (E : Rep V K) (i : I) (x : H V → K) : Prop where
  on : On E x
  away : ∀ j, j ≠ i → On (P j) (atH g j x)

namespace Rest
theorem smul [DecidableEq V] (h : Rest P E i x) (a : K) : Rest P E i (a • x) :=
  ⟨h.on.smul a, fun j d => (h.away j d).smul a⟩

theorem sub [DecidableEq V] (h : Rest P E i x) (k : Rest P E i y) : Rest P E i (x-y) :=
  ⟨h.on.sub k.on, fun j d => (h.away j d).sub (k.away j d)⟩

theorem change (h : Rest P E i x) (e : ∀ j, j ≠ i → P j = Q j) :
    Rest Q E i x := ⟨h.on,fun j d => e j d ▸ h.away j d⟩

variable [Fintype I]
theorem closed (t : Apart (direct g P) E) (h : Rest P E i x)
    (k : On (P i) (atH g i x)) : x = 0 := by
  refine t x ((on_iff g P x).mpr fun j => ?_) h.on
  by_cases w : j = i
  · subst j; exact k
  exact h.away j w

theorem of_on (h : On E x) (k : On (direct g P) x) (i : I) : Rest P E i x :=
  ⟨h,fun j _ => (on_iff g P _).mp k j⟩

theorem energy (e : Plane E) (p : ∀ j, Plane (P j)) (h : Rest P E i x) :
    Polar.energy (atH g i x) = 0 := by
  have z := h.on.energy e
  rw [energy_sum g,sum_eq_single i] at z
  · exact z
  · exact fun j _ n => (h.away j n).energy (p j)
  · simp

theorem polar (e : Plane E) (p : ∀ j, Plane (P j)) (h : Rest P E i x)
    (k : Rest P E i y) : Polar.polar (atH g i x) (atH g i y) = 0 := by
  have z := h.on.polar e k.on
  rw [polar_sum g,sum_eq_single i] at z
  · exact z
  · exact fun j _ n => On.polar (p j) (h.away j n) (k.away j n)
  · simp

end Rest
variable [Fintype I] [DecidableEq V]
  {h : Part g i} {v w : Part g i → K}

structure Witness (P : Family g K) (E : Rep V K) (i : I)
    (h : Part g i) (v : Part g i → K) (x : H V → K) : Prop where
  rest : Rest P E i x
  flat : X h (atH g i x) = 0
  pairs : v ⬝ᵥ Y h (atH g i x) ≠ 0

theorem witness (e : Plane E) (p : ∀ j, Plane (P j)) (t : Apart (direct g P) E)
    (l : Ray h v (P i)) : ∃ x, Witness P E i h v x := by
  obtain ⟨k,n⟩ : ∃ k, v k ≠ 0 := by
    by_contra bad
    exact l.ne (funext fun k => by by_contra m; exact bad ⟨k,m⟩)
  let a := Star.unitVec K k
  let b := put (flat h) 0 a
  obtain ⟨x,u,hx,hu,z⟩ := t.symm.decompose e (plane p) (loneH g i b)
  have f : Rest P E i x := by
    refine ⟨hx,fun j d => ?_⟩
    have y : atH g j x + atH g j u = 0 :=
      (congrArg (atH g j) z).trans (atH_lone_ne g d _)
    rw [eq_neg_of_add_eq_zero_left y]
    exact ((on_iff g P _).mp hu j).neg
  have r := (on_iff g P _).mp hu i
  have q : atH g i x + atH g i u = b :=
    (congrArg (atH g i) z).trans (atH_lone g i _)
  have m : v ⬝ᵥ Y h (atH g i x) ≠ 0 := by
    have y : Y h (atH g i x) + Y h (atH g i u) = a :=
      (congrArg (Y h) q).trans (bot_put ..)
    have w := congrArg (fun y => v ⬝ᵥ y) y
    dsimp only [a] at w
    rw [dotProduct_add,l.perpendicular (p i) r,add_zero,dotProduct_comm v (Star.unitVec K k),
      Star.unit_dot] at w
    rw [w]; exact n
  refine ⟨x,f,?_,m⟩
  obtain ⟨c,d⟩ := l.narrow _ r
  have y : X h (atH g i x) + X h (atH g i u) = 0 := (congrArg (X h) q).trans (top_put ..)
  rw [d] at y
  rw [eq_neg_of_add_eq_zero_left y,← neg_smul]
  have z' : X h (atH g i x) ⬝ᵥ Y h (atH g i x) = 0 :=
    (energy_eq (flat h) _).symm.trans (f.energy e p)
  rw [eq_neg_of_add_eq_zero_left y,← neg_smul,smul_dotProduct,smul_eq_mul] at z'
  rw [(mul_eq_zero.mp z').resolve_right m,zero_smul]

end FastLDMI.Polar.Bundle
