import Rank2.Prime.FlashValue

/-! Every test uses three sites. Avoiding all the nonzero polynomials preserves all existing edges and marks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Numeric.Flash
variable {m d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {W : Cells m K} {k i j : Fin m} {a b t : K} {z : Fin d → K}

omit [DecidableEq K] in
theorem third_value (hd : 3 ≤ d) (hz : Function.Injective z) :
    ∃ x : K, x ≠ 0 ∧ x ≠ 1 := by
  by_contra! h
  have hv (i : Fin d) : z i = 0 ∨ z i = 1 := or_iff_not_imp_left.mpr (h (z i))
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  let k : Fin d := ⟨2,by omega⟩
  have a : z i ≠ z j := hz.ne (by simp [i,j])
  have b : z j ≠ z k := hz.ne (by simp [j,k])
  have c : z i ≠ z k := hz.ne (by simp [i,k])
  rcases hv i with hi|hi <;> rcases hv j with hj|hj <;> rcases hv k with hk|hk <;>
    simp_all only [not_true_eq_false,ne_eq]

omit [DecidableEq K] in
theorem detectable (hd : 3 ≤ d) (hz : Function.Injective z) (hn : ¬(a = 0 ∧ b = 0)) :
    ∃ y, Detect y a b := by
  obtain ⟨x,h₀,h₁⟩ := third_value hd hz
  unfold Detect
  by_contra! h
  have hh : a+b=0 := by simpa using h 1
  have hb : b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))
    linear_combination h x - x * hh
  exact hn ⟨by simpa [hb] using hh,hb⟩

def trio (W : Cells m K) (k i j : Fin m) : Cells 3 K := fun u v =>
  W (Bundle.triple k i j u) (Bundle.triple k i j v)

omit [DecidableEq K] in
theorem safe (hs : Safe W k t) (i j : Fin m) : Safe (trio W k i j) 0 t :=
  ⟨fun p => hs.a (Bundle.triple k i j p),fun p => hs.b (Bundle.triple k i j p)⟩

def Alive (W : Cells m K) (k : Fin m) (a b t : K) :=
  ∀ i j r, (∃ x, (test r).atValue (data (trio W k i j) a b) x ≠ 0) →
    (test r).atValue (data (trio W k i j) a b) t ≠ 0

theorem Alive.safe (h : Alive W k a b t) : Safe W k t := by
  constructor
  · intro i
    change Pulse.A (trio W k i i) 0 t 1 ≠ 0
    rw [←ev_A _ _ a b]
    exact h i i 0 ⟨0, by change (A 1).atValue _ _ ≠ 0; rw [ev_A]; exact (safe_zero ..).a _⟩
  intro i
  change Pulse.B (trio W k i i) 0 t 1 ≠ 0
  rw [←ev_B _ _ a b]
  exact h i i 1 ⟨0, by change (B 1).atValue _ _ ≠ 0; rw [ev_B]; exact (safe_zero ..).b _⟩

theorem Alive.good (h : Alive W k a b t) (hw : Standard W) : Good W k t := by
  refine ⟨h.safe,?_,?_⟩
  · intro i j e
    have hv : (numerator 1 2 1 0).atValue (data (trio W k i j) a b) t ≠ 0 := by
      apply h i j 2
      refine ⟨0,?_⟩
      change (numerator 1 2 1 0).atValue _ _ ≠ 0
      rw [ev_edge (safe_zero _ _)]
      apply mul_ne_zero (mul_ne_zero ((safe_zero ..).b _) ((safe_zero ..).a _))
      change H (shift W k 0) i j ≠ 0
      rw [shift_zero hw]; exact e
    rw [ev_edge (Flash.safe h.safe i j)] at hv
    exact right_ne_zero_of_mul hv
  intro i j e
  have hv : cleared.atValue (data (trio W k i j) a b) t ≠ 0 := by
    apply h i j 3
    refine ⟨0,?_⟩
    change cleared.atValue _ _ ≠ 0
    rw [ev_cleared (safe_zero _ _)]
    have hz := safe_zero (trio W k i j) 0
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hz.b _) (hz.a _)) (hz.b _)) (hz.a _))
    change gap (shift W k 0) i j ≠ 0
    rw [shift_zero hw]; exact e
  rw [ev_cleared (Flash.safe h.safe i j)] at hv
  exact right_ne_zero_of_mul hv

theorem Alive.detect (h : Alive W k a b t) (hd : 3 ≤ d) (hz : Function.Injective z)
    (hn : ¬(a = 0 ∧ b = 0)) : Detect t a b := by
  obtain ⟨x,hx⟩ := detectable hd hz hn
  rw [Detect,←ev_target (trio W k k k)]
  exact h k k 4 ⟨x,by change target.atValue _ _ ≠ 0; rw [ev_target]; exact hx⟩

end Numeric.Flash

end Rank2.Prime
