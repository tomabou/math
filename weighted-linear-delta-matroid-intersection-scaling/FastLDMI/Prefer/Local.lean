import FastLDMI.Prefer.Clip

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit Response
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}
open Crossing
variable {i j : V} {a b : Fin k} {A B : Matrix V V K} {f : V → K} {C : Finset V}
namespace Plan
variable (g : Plan Q w e R o) (u : Ridge.Short s)
include g

omit g in
theorem masked_mul (d : ∀ i, f i ≠ 0 → i ∈ C)
    (m : ∀ i ∈ C, A i = B i) : f ᵥ* A = f ᵥ* B := by
  rw [vecMul_eq_sum,vecMul_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases x : f j = 0
  · rw [x,zero_smul,zero_smul]
  rw [m j (d j x)]

omit g in
theorem fan_row (A : Matrix V V K) (i : V) (f : V → K) :
    (fan i f * A) i = f ᵥ* A := by
  ext j
  rw [Matrix.mul_apply,fan,updateRow_self]; rfl

theorem plain (d : ¬Mark s D a) :
    ∃ c : K, c ≠ 0 ∧ R a = c • (w.L (a.val+1)) (s a).hub := by
  have e : (s a).scope ∩ D = ∅ := by
    rw [inter_comm]
    exact not_nonempty_iff_eq_empty.mp d
  obtain ⟨z,c,v,r,m⟩ := g.answers a
  rw [e] at v m
  have b : z = 0 := funext fun i => v.supp i (notMem_empty _)
  subst z
  refine ⟨c,r.resolve_left (by simp),?_⟩
  ext j
  rw [m,crop]
  by_cases y : j ∈ (s a).scope
  · simp [y,Odd.response]
  have : (w.L (a.val+1)) (s a).hub j = 0 := by
    by_contra x
    exact y ((old_local w a x).mp (w.step a).hub)
  simp [y,this]

theorem physical (d : ¬Mark s D a)
    (m : ∀ i ∈ (s a).scope, (basis w e o a) i = w.L a i) :
    ∃ c : K, c ≠ 0 ∧ R a ᵥ* (basis w e o a)⁻¹ = c • (s a).row := by
  obtain ⟨c,p,b⟩ := g.plain d
  refine ⟨c,p,?_⟩
  rw [b,(w.step a).matrix,fan_row,← masked_mul (fun i v => (w.step a).mask v) m,smul_vecMul,
    vecMul_vecMul,mul_nonsing_inv _ (g.unit a.isLt.le),vecMul_one]

include u
theorem choice (d : ¬Mark s D a)
    (m : ∀ i ∈ (s a).scope, (basis w e o a) i = w.L a i ∧ prices w e o a i = (w.x a).q i) :
    (acts e o a).hub = (s a).hub ∧ (acts e o a).row = (s a).row := by
  obtain ⟨c,p,b⟩ := g.physical d (fun i j => (m i j).1)
  have v := Veil.pivot (w.step a)
  have j := (w.step a).hub
  have h : (acts e o a).hub = (s a).hub := by
    apply g.tie
    rw [b,Pivots.scale p]
    refine ⟨v.trans_ne one_ne_zero,fun i x => ?_⟩
    rw [(m _ j).2,(m _ ((w.step a).mask x)).2]
    exact (w.step a).minimal x
  refine ⟨h,?_⟩
  rw [g.row,b,h,divided_scale p,divided,v,inv_one,one_smul]
  ext i
  by_cases x : (s a).row i = 0
  · rw [trim_zero _ _ _ x,x]
  have z := (w.step a).mask x
  rw [trimFan,if_pos]
  right
  rw [(m i z).2,(m _ j).2,(w.step a).preprice z,(w.step a).preprice j]
  exact u _ _ x

end Plan

end
end FastLDMI.Prefer
