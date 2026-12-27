import WLMI.WeightBits.Trace

/-!
# Scaling, integral auxiliary prices and rational prices

The integral part includes price ranks and the bounded-precision digit
search. A rational price may use any coefficient produced by an adaptive
integral trace. No optimality, support or monotonicity predicates occur in
the height argument.
-/

namespace WLMI.WeightBits

variable {x y z : Rat} {a : Int} {b k t j : Nat} {s input : List Rat}

/-- One history of the additive operations used for integral prices.
Branch tests are implicit in the choice of operands. -/
inductive Integral : Nat → List Rat → Prop
  | init : Integral 0 [0,1]
  | add {s : List Rat} {t : Nat} {x y : Rat}
      (h : Integral t s) (hx : x ∈ s) (hy : y ∈ s) : Integral (t+1) ((x+y) :: s)
  | sub {s : List Rat} {t : Nat} {x y : Rat}
      (h : Integral t s) (hx : x ∈ s) (hy : y ∈ s) : Integral (t+1) ((x-y) :: s)

/-- Bound even a price from an unsuccessful run of the integral search. -/
theorem Integral.atDen (h : Integral t s) : ∀ x ∈ s, AtDen 1 t x := by
  induction h with
  | init =>
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact AtDen.zero ..
    · exact AtDen.one (by decide)
  | add _ hx hy ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (ih _ hx).add (ih _ hy)
    · exact (ih _ hz).mono (Nat.le_succ _)
  | sub _ hx hy ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (ih _ hx).sub (ih _ hy)
    · exact (ih _ hz).mono (Nat.le_succ _)

/-- Coefficients are computed independently of the hypotheses used to
prove their size. Their values may depend on all prior comparisons. -/
def Controller (k : Nat) (x : Rat) : Prop := ∃ t s, Integral t s ∧ t ≤ k ∧ x ∈ s

theorem Controller.repr (h : Controller k x) :
    ∃ a : Int, a.natAbs ≤ 2^k ∧ x = (a : Rat) := by
  obtain ⟨_, _, hrun, hk, hx⟩ := h
  obtain ⟨a, ha, he⟩ := (hrun.atDen _ hx).mono hk
  exact ⟨a,ha,(Rat.mul_one x).symm.trans he⟩

theorem Integral.one_mem (h : Integral t s) : (1 : Rat) ∈ s := by
  induction h with
  | init => simp
  | add _ _ _ ih | sub _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Integral.doublings (j : Nat) : ∃ s, Integral j s ∧ (2 : Rat)^j ∈ s := by
  induction j with
  | zero => exact ⟨[0,1],.init,by simp⟩
  | succ j ih =>
    obtain ⟨s,hs,hj⟩ := ih
    refine ⟨_, .add hs hj hj, ?_⟩
    rw [Rat.pow_succ, show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.mul_add, Rat.mul_one]
    exact List.mem_cons_self ..

theorem Controller.twoPow (hj : j ≤ k) : Controller k ((2 : Rat)^j) := by
  obtain ⟨s,hs,he⟩ := Integral.doublings j
  exact ⟨j,s,hs,hj,he⟩

/-- The update language for unrestricted prices. Integers may enter by
injection or as multipliers. Division is by powers of two. Source lists
contain zero, so a constant can be loaded at any time. -/
inductive Prices (k : Nat) (input : List Rat) : Nat → List Rat → Prop
  | init (h : 0 ∈ input) : Prices k input 0 input
  | add {s : List Rat} {t : Nat} {x y : Rat}
      (h : Prices k input t s) (hx : x ∈ s) (hy : y ∈ s) :
      Prices k input (t+1) ((x+y) :: s)
  | sub {s : List Rat} {t : Nat} {x y : Rat}
      (h : Prices k input t s) (hx : x ∈ s) (hy : y ∈ s) :
      Prices k input (t+1) ((x-y) :: s)
  | load {s : List Rat} {t : Nat} {x : Rat}
      (h : Prices k input t s) (hx : Controller k x) : Prices k input (t+1) (x :: s)
  | scale {s : List Rat} {t : Nat} {x y : Rat}
      (h : Prices k input t s) (hx : x ∈ s) (hy : Controller k y) :
      Prices k input (t+1) ((x*y) :: s)
  | shift {s : List Rat} {t j : Nat} {x : Rat}
      (h : Prices k input t s) (hx : x ∈ s) (hj : j ≤ k) :
      Prices k input (t+1) ((x/(2 : Rat)^j) :: s)

theorem Prices.zero_mem (h : Prices k input t s) : (0 : Rat) ∈ s := by
  induction h with
  | init hin => exact hin
  | add _ _ _ ih | sub _ _ _ ih | load _ _ ih | scale _ _ _ ih | shift _ _ _ ih =>
    exact List.mem_cons_of_mem _ ih

theorem Prices.trace (h : Prices k input t s) : Trace k input t s := by
  have hone : (1 : Int).natAbs ≤ 2^k := Nat.two_pow_pos _
  have hzero : (0 : Int).natAbs ≤ 2^k := Nat.zero_le _
  have hneg : (-1 : Int).natAbs ≤ 2^k := Nat.two_pow_pos _
  induction h with
  | init => exact .init
  | add _ hx hy ih =>
    refine .step (q:=1) ih hx hy hone hone hzero (by decide) (Nat.two_pow_pos _) ?_
    change _ * (1 : Rat) = _ * (1 : Rat) + _ * (1 : Rat) + 0
    rw [Rat.mul_one, Rat.mul_one, Rat.mul_one, Rat.add_zero]
  | sub _ hx hy ih =>
    refine .step (q:=1) ih hx hy hone hneg hzero (by decide) (Nat.two_pow_pos _) ?_
    rw [Rat.intCast_neg]
    change _ * (1 : Rat) = _ * (1 : Rat) + _ * (-1 : Rat) + 0
    rw [Rat.mul_one, Rat.mul_one, Rat.mul_neg, Rat.mul_one, Rat.add_zero, Rat.sub_eq_add_neg]
  | load prev hx ih =>
    obtain ⟨a, ha, rfl⟩ := hx.repr
    refine .step (q:=1) ih prev.zero_mem prev.zero_mem hzero hzero ha
      (by decide) (Nat.two_pow_pos _) ?_
    change _ * (1 : Rat) = _
    rw [Rat.mul_one, Rat.zero_mul, Rat.add_zero, Rat.zero_add]
  | scale _ hx hy ih =>
    obtain ⟨a, ha, rfl⟩ := hy.repr
    refine .step (q:=1) ih hx hx ha hzero hzero (by decide) (Nat.two_pow_pos _) ?_
    change _ * (1 : Rat) = _ + _ * (0 : Rat) + 0
    rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.add_zero]
  | @shift s t j x _ hx hj ih =>
    refine .step (q:=2^j) ih hx hx hone hzero hzero (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right (by decide) hj) ?_
    rw [Rat.natCast_pow]
    change (x/(2 : Rat)^j) * (2 : Rat)^j = x * (1 : Rat) + x * (0 : Rat) + 0
    have hn : (2 : Rat)^j ≠ 0 := by
      have hp := Rat.natCast_pos.mpr (Nat.two_pow_pos j)
      rw [Rat.natCast_pow] at hp
      exact Rat.ne_of_gt hp
    rw [Rat.div_mul_cancel hn, Rat.mul_one, Rat.mul_zero, Rat.add_zero, Rat.add_zero]

theorem Prices.height {P : Nat} (h : Prices k input t s)
    (initial : Common input b) (ops : t ≤ P) (aux : k ≤ P) (hz : z ∈ s) :
    Height z (b+P*(P+2)) :=
  h.trace.height_uniform initial ops aux hz

end WLMI.WeightBits
