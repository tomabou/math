import WLMI.ColorHeight.GuardColumns
import WLMI.Scaling.LayerTheorem

/-! # Totalized column selection, even on singular panels

Every nonzero column of a zero-or-unit matrix reappears among the
selected columns. Applying a generalized inverse to that column gives
a unit column by the pivot property. No nonsingularity assumption is used.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits.UnitColumns
open Gauss Normalize
variable {K : Type} [Field K] {r n t b c : ℕ}
    {A : Tab K r n} {w : Wt n} {v : Normalize.Panel n r}
set_option maxHeartbeats 700000

theorem hits (h : ∀ e, Sees A w v e) (e : Fin n) (i : Fin r) (he : A i e ≠ 0) :
    ∃ l, A i (v l) ≠ 0 := by
  let z : Fin r → K := fun j => if j = i then 1 else 0
  have hz (j : Fin n) : Matrix.vecMul z (Matrix.of A) j = A i j := by
    simp [z,Matrix.vecMul,dotProduct,ite_mul]
  obtain ⟨l,_,hl⟩ := h e z (by rwa [hz])
  exact ⟨l,by rwa [hz] at hl⟩

theorem full {M B : Sq K r} (h : Full M B) (i j : Fin r) (he : M i j ≠ 0) :
    ∃ k, M i k ≠ 0 ∧ UnitAt (B*M) k := by
  have hne : (M*(B*M)) i j ≠ 0 := by rw [← sub_eq_zero.mp h.done]; exact he
  rw [Matrix.mul_apply] at hne
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨k,left_ne_zero_of_mul hk,(h.piv k).resolve_left ?_⟩
  intro hz
  exact right_ne_zero_of_mul hk (hz.mul M j)

theorem transform (h : UnitColumns (Matrix.of A)) (hv : ∀ e, Sees A w v e)
    {B : Sq K r} (hB : Full (minor A v) B) :
    UnitColumns (B * Matrix.of A) := by
  intro j e hje u
  have hh := hje
  rw [Matrix.mul_apply] at hh
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  have he : A i e ≠ 0 := right_ne_zero_of_mul hi
  obtain ⟨t,ht⟩ := hits hv e i he
  obtain ⟨k,hk,hu⟩ := full hB i t ht
  have eq (s : Fin r) : (B * Matrix.of A) s e = (B * minor A v) s k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro z _
    rw [h i e he z]
    change _ = _ * Matrix.of A z (v k)
    rw [h i (v k) hk z]
  have hj : j = k := by
    by_contra hn
    exact hje ((eq j).trans ((hu j).trans (ite_eq_right hn)))
  rw [eq u,hu u,hj]

variable [DecidableEq K]

theorem normal (h : UnitColumns (Matrix.of A)) (R : Rect K r r c)
    (d : Fin n) (E : Rect K r (r+r) t) (O : Reduce.Sort.Routine K n (r+r) b)
    (p : ℕ) (hp : n ≤ p*r) (w : Wt n) :
    UnitColumns (Matrix.of (Normalize.normal R d E O p A w).1) :=
  h.transform (select_sees d E O A w hp) (R.spec _)

theorem build (h : UnitColumns (Matrix.of A)) (P : Scheme K (2*(r+r)) t)
    (ht : 0 < t) (hr : 0 < r) (hn : r ≤ n) (w : Wt n) :
    UnitColumns (Matrix.of ((Normalize.build P ht hr hn).out A w).1) := by
  unfold Normalize.build
  obtain ⟨hc,hb⟩ := MM.chunks hr hn
  exact normal h _ _ _ _ _ hc w

theorem method (h : UnitColumns (Matrix.of A)) (P : MM.Square) (hr : 0 < r) (hn : r ≤ n)
    (w : Wt n) : UnitColumns (Matrix.of ((Layer.method P hr hn).out A w).1) :=
  h.build (scheme P (a:=2) (d:=1) (by decide) _)
    (Fast.stretch_pos P (a:=2) (d:=1) _) hr hn w

end WLMI.ThreadBits.Digits.UnitColumns
