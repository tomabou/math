import Rank2.Complete.Proof
import Rank2.OnlineLoop.Final

/-!
The same pair of deterministic procedures works over every field, in
all shapes. Use `full = false` for the rank only and `full = true` for rank
and the lexicographically first support. `UniformResult.Statement`
specifies both the rank-two factor input and dense coefficient arrays.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2
open UniformResult Complete

variable {ε : ℝ}

/-- The main theorem. The program (including the two online evaluators)
is chosen at fixed positive slack, before any dimension or field.
`Statement` bounds the worst case by input shape, and adds the explicit
scan term on dense arrays. `Binary` includes unreduced rational arithmetic
and the work counter, using a polynomial in the binary input length. -/
theorem uniform (hε : 0 < ε) :
    ∃ (f : Complete.Program) (A : ℝ), 0 < A ∧ f.Checked ε ∧
      ∀ full, Stable (f.run full) ∧ Complete.Binary (f.run full) ∧
        Statement (f.run full) full (fun n p m =>
          A * ((extent n p m:ℝ)^(9/4+ε) +
            (width m:ℝ)^((if full then (7:ℝ)/2 else 599/200)+ε))) :=
  Complete.both OnlineLoop.complete hε

/-- The bound before replacing the number of retained coefficients
`min m (n*p)` by the original number of variables. -/
theorem uniform_compressed (hε : 0 < ε) :
    ∃ (f : Complete.Program) (A : ℝ), Guarantees f ε A :=
  Complete.compressed OnlineLoop.complete hε

/-- A strict subcubic bound in the total dimension, without a
restriction on the aspect ratio. The two exponents are 2.996 and 3.501. -/
theorem uniform_strict :
    ∃ (f : Complete.Program) (A : ℝ), 0 < A ∧ f.Checked (1/1000) ∧
      (2996:ℝ)/1000 < 3 ∧ ∀ full,
        Stable (f.run full) ∧ Complete.Binary (f.run full) ∧
        Statement (f.run full) full (fun n p m =>
          A * (extent n p m:ℝ)^(if full then (3501:ℝ)/1000 else 2996/1000)) := by
  have hε : (0:ℝ) < 1/1000 := by norm_num
  obtain ⟨f,A,hA,hf,h⟩ := Complete.both OnlineLoop.complete hε
  refine ⟨f,A*2,by positivity,hf,by norm_num,fun full =>
    ⟨(h full).1,(h full).2.1,(h full).2.2.mono ?_⟩⟩
  intro n p m
  rw [mul_assoc]
  have ht := overall_cost hε full n p m
  rw [strict_exponent] at ht
  exact mul_le_mul_of_nonneg_left ht hA.le

/-- With `1+n+p+m ≤ H*(1+m)` the same procedure has the stated
exponents in the number of variables. Both modes use the same constant
and the same program, independent even of the aspect bound `H`. -/
theorem uniform_width (hε : 0 < ε) :
    ∃ (f : Complete.Program) (A : ℝ), 0 < A ∧ f.Checked ε ∧
      ∀ (H : ℝ), 0 < H → ∀ (n p m : ℕ) (full : Bool),
      (extent n p m:ℝ) ≤ H * width m →
      ∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K) (h : K → ℕ),
        let r := f.run full K h a
        r.val.1 = Pencil.rank a (Support.all m) ∧
        (r.work:ℝ) ≤ A * (H^(9/4+ε)+1) *
          (width m:ℝ)^((if full then (7:ℝ)/2 else 599/200)+ε) ∧
        (full = true → Pencil.Solution a r.val.1 r.val.2) := by
  obtain ⟨f,A,hA,hf,h⟩ := Complete.both OnlineLoop.complete hε
  refine ⟨f,A,hA,hf,?_⟩
  intro H hH n p m full hn K _ _ a g
  obtain ⟨_,hs⟩ := (h full).2.2
  obtain ⟨_,hw,ha,_⟩ := hs n p m
  obtain ⟨hr,hc,hx⟩ := ha K a g
  refine ⟨hr,?_,hx⟩
  rw [mul_assoc]
  exact (Nat.cast_le.mpr hc).trans (hw.trans
    (mul_le_mul_of_nonneg_left (balanced_cost hε hH hn) hA.le))

end Rank2

