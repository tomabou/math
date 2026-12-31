import Rank2.OnlineExtension.Power
import Rank2.OnlineTower.Trace

/-! Two elementary tests and a scan of the supplied first field.
Powers in the odd test use binary exponentiation. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

def hunt (z : Vector K q) (f : K → Run Bool) : (k : ℕ) → k ≤ q → Run K
  | 0, _ => .step 0 8
  | i+1, h =>
    let prev := hunt z f i (by omega)
    let x := z.get ⟨i,h⟩
    let r := f x
    ⟨if r.val then x else prev.val,prev.work+r.work+32,max prev.peak r.peak⟩

theorem hunt_prefix {P : K → Prop} (z : Vector K q) {f : K → Run Bool}
    (hf : ∀ x : K, Post (f x) w 0 (fun b => b = true ↔ P x))
    (k : ℕ) (h : k ≤ q) :
    Post (hunt z f k h) (8+k*(w+32)) 0
      (fun x => ∀ j : Fin q, j.val < k → P (z.get j) → P x) := by
  induction k with
  | zero =>
    refine ⟨fun j hj => ?_,by simp [hunt,Run.step],le_rfl⟩
    omega
  | succ k ih =>
    have ht := ih (by omega)
    have hu := hf (z.get ⟨k,h⟩)
    rw [hunt]
    refine ⟨?_,?_,max_le ht.peak hu.peak⟩
    · intro j hj hj'
      dsimp only
      split
      · exact hu.val.mp (by assumption)
      · by_cases hlt : j.val < k
        · exact ht.val j hlt hj'
        have he : j = ⟨k,h⟩ := Fin.ext (by simp only; omega)
        subst j
        exact absurd (hu.val.mpr hj') (by assumption)
    · dsimp only
      have := ht.work
      have := hu.work
      rw [Nat.succ_mul]
      omega

theorem hunt_ok {P : K → Prop} (z : Vector K q) (hz : Function.Surjective z.get)
    {f : K → Run Bool} (hf : ∀ x : K, Post (f x) w 0 (fun b => b = true ↔ P x))
    (hp : ∃ x : K, P x) : Post (hunt z f q le_rfl) (8+q*(w+32)) 0 P := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨j,rfl⟩ := hz x
  exact (hunt_prefix z hf q le_rfl).imp (fun _ h => h j j.isLt hx)

variable [DecidableEq K]

def artin (e : ℕ) (x : K) : Run Bool :=
  let v := traceStep x e
  ⟨decide (v.val ≠ 0),v.work+8,v.peak⟩

theorem artin_ok (e : ℕ) (x : K) :
    Post (artin e x) (16*(e+1)) 0 (fun b => b = true ↔ (traceStep x e).val ≠ 0) := by
  obtain ⟨hw,hp⟩ := trace_cost x e
  refine ⟨by simp [artin],?_,hp.le⟩
  simp only [artin,hw,Nat.mul_add]
  omega

def euler (q : ℕ) (x : K) : Run Bool :=
  let v := OnlineExtension.Span.power x (q/2)
  ⟨decide (x ≠ 0 ∧ v.val ≠ 1),v.work+16,v.peak⟩

theorem euler_ok [Fintype K] (hc : ringChar K ≠ 2) (h : Fintype.card K = q) (x : K) :
    Post (euler q x) (32*limit q+16) 0 (fun b => b = true ↔ ¬ IsSquare x) := by
  have hv := OnlineExtension.Span.power_ok x (q/2)
  refine ⟨?_,?_,hv.peak⟩
  · simp only [euler,decide_eq_true_eq,hv.val]
    by_cases hx : x = 0
    · simp [hx]
    rw [FiniteField.isSquare_iff hc hx,h]
    simp [hx]
  · exact Nat.add_le_add_right (hv.work.trans
      (Nat.mul_le_mul_left _ (limit_mono (Nat.div_le_self _ _)))) _

def biased (q : ℕ) (D x : K) : Run Bool :=
  let v := euler q (x*x-D)
  ⟨v.val,v.work+8,v.peak⟩

theorem biased_ok [Fintype K] (hc : ringChar K ≠ 2) (h : Fintype.card K = q) (D x : K) :
    Post (biased q D x) (32*limit q+24) 0 (fun b => b = true ↔ ¬ IsSquare (x^2-D)) := by
  have hv := euler_ok hc h (x*x-D)
  rw [pow_two]
  exact ⟨hv.val,by simp only [biased]; have := hv.work; omega,hv.peak⟩

end Rank2.OnlineTower
