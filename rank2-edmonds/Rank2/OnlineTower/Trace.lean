import Rank2.OnlineExtension.Tower
import Rank2.UniformExtension.TowerStep

/-! Additive trace test for Artin–Schreier lifting in characteristic two.
The test uses only the explicit extension degree.  Existence follows by
degree, without computing any field basis or its dual. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

def traceStep (x : K) : ℕ → Run K
  | 0 => .step 0 8
  | j+1 =>
    let v := traceStep x j
    ⟨x+v.val*v.val,v.work+16,v.peak⟩

theorem trace_cost (x : K) (e : ℕ) :
    (traceStep x e).work = 8+16*e ∧ (traceStep x e).peak = 0 := by
  induction e with
  | zero => exact ⟨rfl,rfl⟩
  | succ e ih => simp only [traceStep,ih.1,ih.2,Nat.mul_succ,add_assoc,and_self]

open Polynomial

noncomputable def trPoly (K : Type) [Field K] : ℕ → K[X]
  | 0 => 0
  | n+1 => X + trPoly K n ^ 2

theorem trace_eval (x : K) (e : ℕ) :
    (trPoly K e).eval x = (traceStep x e).val := by
  induction e with
  | zero => simp [trPoly,traceStep,Run.step]
  | succ e ih => simp only [trPoly,eval_add,eval_X,eval_mul,ih,pow_two,traceStep]

theorem trace_degree (K : Type) [Field K] (e : ℕ) :
    (trPoly K (e+1)).natDegree = 2^e := by
  induction e with
  | zero => simp [trPoly]
  | succ e ih =>
    rw [trPoly,natDegree_add_eq_right_of_natDegree_lt]
    · rw [natDegree_pow,ih,pow_succ',Nat.mul_comm]
    rw [natDegree_X,natDegree_pow,ih]
    have h : 0 < 2^e := by positivity
    omega

theorem trace_exists (he : 0 < e) (hq : q = 2^e)
    (z : Vector K q) (hz : Function.Injective z.get) :
    ∃ x : K, (traceStep x e).val ≠ 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  by_contra! hall
  have h := (trPoly K (n+1)).eq_zero_of_natDegree_lt_card_of_eval_eq_zero hz
    (fun i => (trace_eval _ _).trans (hall (z.get i))) (by
      rw [trace_degree,Fintype.card_fin,hq,pow_succ]
      have : 0 < 2^n := by positivity
      omega)
  have h' := trace_degree K n
  rw [h,natDegree_zero] at h'
  exact (by positivity : 0 < 2^n).ne h'

theorem trace_artin (hc : (2:K) = 0) (x : K) (e : ℕ) :
    (traceStep (x^2+x) e).val = x + x^(2^e) := by
  have hsum (a b : K) : (a+b)^2 = a^2+b^2 := by
    rw [add_sq,hc,zero_mul,zero_mul,add_zero]
  have hpair (a : K) : a + a = 0 := by rw [←two_mul,hc,zero_mul]
  induction e with
  | zero => simpa [traceStep,Run.step] using (hpair x).symm
  | succ e ih =>
    simp only [traceStep,ih,←pow_two,hsum,pow_succ 2 e,pow_mul]
    rw [add_comm (x^2) x,add_assoc,←add_assoc (x^2),hpair,zero_add]

theorem trace_avoids [Fintype K] (hc : (2:K) = 0)
    (he : Fintype.card K = 2^e) {D : K} (hn : (traceStep D e).val ≠ 0) (x : K) :
    x^2 ≠ D + 1*x := by
  intro hx
  have ht : x^2+x = D := by
    rw [hx,one_mul,add_assoc,←two_mul,hc,zero_mul,add_zero]
  apply hn
  rw [←ht,trace_artin hc,←he,FiniteField.pow_card,←two_mul,hc,zero_mul]

end Rank2.OnlineTower
