import FastLDMI.Bundle.Weave

/-!
# Filtered direct sums and simultaneous flips
-/
open Matrix Finset Sum
open scoped Matrix
namespace FastLDMI.Polar.Bundle
variable {V I K : Type} (g : V → I) [Field K] [DecidableEq I]
  {C : Changes g K} {q r : V → ℤ}

theorem weave_at (C : Changes g K) (i : I) (x y : H (Part g i)) :
    weave g C (here g i x) (here g i y) = C i x y := by
  rw [weave_row]; exact congrFun (atH_lone ..) _

theorem weave_off (C : Changes g K) {i j : I} (e : j ≠ i)
    (x : H (Part g i)) (y : H (Part g j)) :
    weave g C (here g i x) (here g j y) = 0 := by
  rw [weave_row]; exact congrFun (atH_lone_ne g e _) _

theorem weave_filter :
    Respects (price q) (price r) (weave g C) ↔
      ∀ i, Respects (price (atV g i q)) (price (atV g i r)) (C i) := by
  constructor
  · intro h i x y n
    rw [← at_price,← at_price]
    exact @h (here g i x) (here g i y) (by rw [weave_at]; exact n)
  · intro h x y n
    induction x using allH g with
    | h i x =>
      induction y using allH g with
      | h j y =>
        by_cases d : j = i
        · subst j; rw [weave_at] at n
          have t := h i n
          rw [← at_price,← at_price] at t; exact t
        exact (n (weave_off g _ d _ _)).elim

theorem lead_weave (q r : V → ℤ) (C : Changes g K) :
    lead (price q) (price r) (weave g C) =
      weave g (fun i => lead (price (atV g i q)) (price (atV g i r)) (C i)) := by
  ext x y
  induction x using allH g with
  | h i x =>
    induction y using allH g with
    | h j y =>
      rw [lead_apply]
      by_cases d : j = i
      · subst j; rw [weave_at,weave_at,lead_apply,← at_price,← at_price]; rfl
      · rw [weave_off g _ d,weave_off g _ d]; simp

variable [Fintype V] [Fintype I] [DecidableEq V]

theorem weave_preserves (h : ∀ i, Preserves (atV g i q) (atV g i r) (C i)) :
    Preserves q r (weave g C) :=
  ⟨weave_iso g fun i => (h i).toIso,(weave_filter g).mpr fun i => (h i).filtered⟩

theorem weave_count (h : ∀ i, Preserves (fun _ => 1) (fun _ => 1) (C i)) :
    Preserves (fun _ => 1) (fun _ => 1) (weave g C) := weave_preserves g h

theorem weave_turn (D : Finset V) :
    weave g (fun i => turn K (cut g i D)) = turn K D := by
  apply Matrix.ext_of_mulVec_single
  intro x
  refine eqH g fun i => ?_
  rw [weave_mv,turn_mv,turn_mv]
  ext u
  apply congrArg (Star.unitVec K x)
  rcases u with j|j <;> by_cases y : j.val ∈ D <;> simp [here,changeAt,y]

theorem weave_slide (A : Squares g K) :
    weave g (fun i => slide (A i)) = slide (blocks g A) := by
  apply Matrix.ext_of_mulVec_single
  intro x
  refine eqH g fun i => ?_
  rw [weave_mv,slide_mv,slide_mv]
  apply pos_mom
  · rfl
  · change _ = atV g i (blocks g A *ᵥ _ + _)
    have p (x y : V → K) : atV g i (x+y) = atV g i x + atV g i y := rfl
    rw [p,blocks_mv]; rfl

theorem weave_coord (C : Changes g K) (J : Finset V) :
    Same (direct g (fun i => C i * graph (cut g i J) 0))
      (weave g C * graph J 0) := by
  rw [← weave_direct]; exact (coordinate g J).map _

end FastLDMI.Polar.Bundle
