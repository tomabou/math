import WLMI.WeightBits.Propagation

/-!
# A common denominator for all prefixes of an adaptive computation

At each step one entry is appended to the history (stored in reverse).
Every reference can reuse any older entry. The construction thus accounts
for sharing without unfolding the computation into a formula.
-/

namespace WLMI.WeightBits

variable {b c d e k t : Nat} {x y z : Rat} {xs ys : List Rat}

/-- The entire list has one positive denominator, with the same exponent
bound on that denominator and all scaled numerators. -/
def Common (xs : List Rat) (b : Nat) : Prop :=
  ∃ d : Nat, 0 < d ∧ d ≤ 2^b ∧ ∀ x ∈ xs, AtDen d b x

theorem Common.height (h : Common xs b) (hx : x ∈ xs) : Height x b := by
  obtain ⟨_, hd, hb, hs⟩ := h
  exact (hs x hx).height hd hb

theorem Common.mono (h : Common xs b) (hu : b ≤ c) : Common xs c := by
  obtain ⟨d, hd, hb, hs⟩ := h
  exact ⟨d, hd, Nat.le_trans hb (Nat.pow_le_pow_right (by decide) hu),
    fun x hx => (hs x hx).mono hu⟩

theorem Common.nil : Common [] 0 := ⟨1,by decide,by decide,by simp⟩

theorem Common.cons (h : Common xs b) (hx : Height x c) : Common (x :: xs) (b+c) := by
  obtain ⟨d,hd,hb,hs⟩ := h
  refine ⟨d*x.den, Nat.mul_pos hd (Nat.pos_of_ne_zero x.den_nz), ?_, ?_⟩
  · rw [Nat.pow_add]; exact Nat.mul_le_mul hb hx.2
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [Nat.mul_comm, Nat.add_comm]
      exact hx.atDen.scale hb
    · exact (hs y hy).scale hx.2

/-- Nonuniform input lengths add. This includes the empty input. -/
theorem Common.of_budgets (s : List Rat) (w : Rat → Nat) (h : ∀ x ∈ s, Height x (w x)) :
    Common s (s.map w).sum := by
  induction s with
  | nil => exact Common.nil
  | cons x s ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_comm]
    exact (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))).cons
      (h x (List.mem_cons_self ..))

theorem Common.of_heights (h : ∀ x ∈ xs, Height x b) : Common xs (xs.length*b) := by
  induction xs with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Common.nil
  | cons x s ih =>
    rw [List.length_cons, Nat.succ_mul]
    exact (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))).cons
      (h x (List.mem_cons_self ..))

/-- Given two old values, an adaptive instruction can choose any signed
coefficients and a positive divisor with exponents bounded by k.
No assumption on how the choices were made is needed. -/
inductive Trace (k : Nat) (input : List Rat) : Nat → List Rat → Prop
  | init : Trace k input 0 input
  | step {s : List Rat} {t : Nat} {x y z : Rat} {a u v : Int} {q : Nat}
      (past : Trace k input t s)
      (hx : x ∈ s) (hy : y ∈ s)
      (ha : a.natAbs ≤ 2^k) (hu : u.natAbs ≤ 2^k) (hv : v.natAbs ≤ 2^k)
      (hq : 0 < q) (hq' : q ≤ 2^k)
      (eq : z * (q : Rat) = x * (a : Rat) + y * (u : Rat) + (v : Rat)) :
      Trace k input (t+1) (z :: s)

theorem AtDen.change_divisor (hx : AtDen d b (x * (e : Rat))) : AtDen (d*e) b x := by
  obtain ⟨a, ha, he⟩ := hx
  exact ⟨a, ha, by rw [Nat.mul_comm, Rat.natCast_mul, ← Rat.mul_assoc, he]⟩

theorem Common.step (h : Common xs b) {a u v : Int} {q : Nat}
    (hx : x ∈ xs) (hy : y ∈ xs)
    (ha : a.natAbs ≤ 2^k) (hu : u.natAbs ≤ 2^k) (hv : v.natAbs ≤ 2^k)
    (hq : 0 < q) (hq' : q ≤ 2^k)
    (eq : z * (q : Rat) = x * (a : Rat) + y * (u : Rat) + (v : Rat)) :
    Common (z :: xs) (b+(k+2)) := by
  obtain ⟨d, hd, hb, hs⟩ := h
  have hc : AtDen d (b+k) (v : Rat) := by
    have hv' := (AtDen.one hb).mulInt hv
    rw [Rat.one_mul] at hv'
    exact hv'
  refine ⟨d*q, Nat.mul_pos hd hq, ?_, ?_⟩
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul hb (Nat.le_trans hq' (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · apply AtDen.change_divisor
      rw [eq, ← Nat.add_assoc]
      exact (((hs x hx).mulInt ha).add ((hs y hy).mulInt hu)).add (hc.mono (by omega))
    · exact ((hs r hr).scale hq').mono (by omega)

theorem Trace.common (run : Trace k xs t ys) (h : Common xs b) :
    Common ys (b+t*(k+2)) := by
  induction run with
  | init => rw [Nat.zero_mul, Nat.add_zero]; exact h
  | @step s n x y z a u v q _ hx hy ha hu hv hq hq' eq ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.step hx hy ha hu hv hq hq' eq

/-- Every reduced numerator and denominator in the history satisfies a
linear bound in the number of operations and the coefficient exponent. -/
theorem Trace.height (run : Trace k xs t ys) (h : ∀ x ∈ xs, Height x b) (hz : z ∈ ys) :
    Height z (xs.length*b+t*(k+2)) :=
  (run.common (Common.of_heights h)).height hz

theorem Trace.height_budgets (run : Trace k xs t ys) (w : Rat → Nat)
    (h : ∀ x ∈ xs, Height x (w x)) (hz : z ∈ ys) :
    Height z ((xs.map w).sum+t*(k+2)) :=
  (run.common (Common.of_budgets xs w h)).height hz

/-- An arbitrary tape, including a stopped prefix, is enough. There is
no expectation or probability qualifier in this bound. -/
theorem Trace.height_uniform {P : Nat} (run : Trace k xs t ys)
    (h : Common xs b) (ops : t ≤ P) (coef : k ≤ P) (hz : z ∈ ys) :
    Height z (b+P*(P+2)) :=
  ((run.common h).height hz).mono (Nat.add_le_add_left
    (Nat.mul_le_mul ops (Nat.add_le_add_right coef _)) _)

end WLMI.WeightBits
