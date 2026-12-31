import Rank2.Dense.Apply
import Rank2.Dense.Precision

/-! An executable generator for the dense interface. It is given
exactly the same four naturals and mode bit as the factor generator.
The read lower bound is for the same algorithm, even for rank alone. -/
set_option autoImplicit false
namespace Rank2.Audit.Dense
open Code Polynomial Synth

variable {n p m s : ℕ} {full : Bool} {D ε : ℝ}

theorem start_bound {q : Rank2.Solver n p m} (hε : 0 < ε)
    (hq : Normal.Simple (2+n+p+m) q)
    (hw : (q.longest:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) +
        (width m:ℝ)^((if full then 7/2 else 599/200)+ε))) :
    ((start q).longest:ℝ) ≤ 454*((m+1:ℝ)*n*p) +
      (D+3)*((extent n p m:ℝ)^(9/4+ε) +
        (width m:ℝ)^((if full then 7/2 else 599/200)+ε)) := by
  have hn : (1:ℝ) ≤ extent n p m := by
    exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  have hh : (extent n p m:ℝ) ≤ (extent n p m:ℝ)^(9/4+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1:ℝ) ≤ 9/4+ε by linarith)
  have hm : (0:ℝ) ≤ (width m:ℝ)^((if full then 7/2 else 599/200)+ε) := by positivity
  apply (show ((start q).longest:ℝ) ≤ ((454*((m+1)*n*p)+3*extent n p m+q.longest:ℕ):ℝ)
    from Nat.cast_le.mpr (startup hq).cost).trans
  push_cast
  linarith only [hh,hm,hw]

def Guarantee (s : ℕ) (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
    let q := generate s n p m full
    Checked (2+n+p+m) q ∧
    (q.longest:ℝ) ≤ 454*((m+1:ℝ)*n*p) +
      D*((extent n p m:ℝ)^(9/4+ε) +
         (width m:ℝ)^((if full then 7/2 else 599/200)+ε)) ∧
    (∀ (K : Type) [Field K] [DecidableEq K] (h : K → ℕ),
      (m+1)*n*p ≤ (q.run h (0 : Buffers n p m K)).work ∧
      ∀ a : Buffers n p m K, Promise 2 a →
        let R := q.run h a
        Ordered full a R.val ∧ R.work ≤ q.longest) ∧
    (∀ a : Buffers n p m ℚ, Promise 2 a → Covers q a (P.eval (binary a)))

theorem guarantee (hε : 0 < ε) (hh : Contract ε (program s)) : Guarantee s ε := by
  obtain ⟨D,P,hD,H⟩ := hh
  refine ⟨D+3,Precision.bound (wrap P),by positivity,fun n p m full => ?_⟩
  obtain ⟨hq,Hq,hp⟩ := H n p m full
  have ht := (startup hq).legal
  have hw := (Hq ℚ (0 : Data n p m ℚ) bits).2.2.1
  refine ⟨ht,start_bound hε hq hw,?_,fun a ha => covers ht a (start_peak a ha hp)⟩
  intro K _ _ h
  let q := generate s n p m full
  have hc (a : Buffers n p m K) (ha : Promise 2 a) :
      Ordered full a (q.run h a).val := by
    apply start_correct ha
    intro x
    obtain ⟨hr,hw,_,hs⟩ := Hq K x h
    exact ⟨hr,hw,hs⟩
  refine ⟨?_,fun a ha => ⟨hc a ha,work_le _ _ _⟩⟩
  have ha (a : Buffers n p m K) (hp : Promise 2 a) :
      ((q.seq .fst).run h a).val = fracRank (symbol a) :=
    (hc a hp).rank
  simpa only [Code.run, Run.bind_work, Run.pure, Nat.add_zero] using
    rank_two_lower (q.seq .fst) h ha

end Rank2.Audit.Dense
