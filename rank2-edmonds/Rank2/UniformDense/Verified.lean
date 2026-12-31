import Rank2.UniformDense.Apply
import Rank2.Precision.Execution

/-! Joint handoff theorem for an arbitrary certified solver family.
The solver is supplied as a parameter. The startup cost, bounds on
bit lengths and rank/support statements use the identical execution. -/
set_option autoImplicit false
namespace Rank2.UniformDense
open Audit.Dense Polynomial
variable {n p m b : ℕ} {q : Solver n p m} {ε : ℝ} {f : Synth.Family}
    {z : Input ℚ n p m} {P : ℕ[X]}

structure Coverage (q : Solver n p m) (z : Input ℚ n p m) (b : ℕ) : Prop where
  peak : (launch q bits z).peak ≤ b
  output : Precision.Stored b (Both Index (Mask m)) (launch q bits z).val
  run : ¬(n=0 ∨ p=0) →
    Safe (buffers z) (native bits z) (ceiling (Audit.Dense.binary (buffers z))) ∧
    Precision.Covers q (decode (native bits z).val) b

noncomputable def polynomial (P : ℕ[X]) : ℕ[X] := wrap P + (8*X+36) + X + 3

theorem cover (hp : Promise 2 (buffers z)) (hq : Normal.Simple (2+n+p+m) q)
    (hw : ∀ x : Data n p m ℚ, (q.run bits x).peak ≤ P.eval (inputLength x)) :
    Coverage q z ((polynomial P).eval (Audit.Dense.binary (buffers z))) := by
  let b := (polynomial P).eval (Audit.Dense.binary (buffers z))
  let L := Audit.Dense.binary (buffers z)
  have he : b = (wrap P).eval L + ceiling L + L + 3 := by
    simp [b,L,polynomial,ceiling]
  have h₀ : (launch q bits z).peak ≤ b :=
    (launch_peak hp hw).trans ((Precision.eval_le _ (length_le _)).trans (show (wrap P).eval L ≤ b by omega))
  by_cases h : n=0 ∨ p=0
  · refine ⟨h₀,?_,fun hn => False.elim (hn h)⟩
    rw [launch,ite_eq_left h]
    change Precision.Stored b (Both Index (Mask m)) (emptyMask m).val
    rw [(emptyMask_ok m).1]
    exact ⟨.number (by simp),fun _ => .flag _⟩
  let x := decode (native bits z).val
  have hx : (q.run bits x).peak ≤ b := by
    rw [launch,ite_eq_right h] at h₀
    exact (le_max_right _ _).trans h₀
  have hd : (2+n+p+m).size ≤ b :=
    (dimension_le (buffers z)).trans (show L+3 ≤ b by omega)
  have hy := (native_rational hp).2.short
  have hl : ceiling (length (buffers z)) ≤ b := by
    have h₁ : length (buffers z) ≤ L := length_le _
    unfold ceiling at *
    omega
  have hs : Precision.Stored b (Data n p m) x :=
    ⟨fun i j => Precision.scalar ((hy.1 i j).trans hl),
      fun k i j => Precision.scalar ((hy.2.1 i (k,j)).trans hl),
      fun k i j => Precision.scalar ((hy.2.2 (k,i) j).trans hl)⟩
  obtain ⟨ha,hv⟩ := Precision.walk hq hd hs hx
  refine ⟨h₀,?_,fun _ => ⟨native_safe hp,hs,hx,ha,hv⟩⟩
  rw [launch,ite_eq_right h]
  exact hv

/-- The additive dense term is for the uniform front end, including
the setup, all dimension checks, loops, indexing, storage and scans. -/
def Transfer (ε : ℝ) (f : Synth.Family) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ) (full : Bool),
    let q := f n p m full
    (∀ (K : Type) [Field K] [DecidableEq K] (v : Input K n p m) (h : K → ℕ),
      Promise 2 (buffers v) →
        let r := launch q h v
        Ordered full (buffers v) r.val ∧
        (r.work:ℝ) ≤ 700*((m:ℝ)*n*p) +
          D*((extent n p m:ℝ)^(9/4+ε) +
          (width m:ℝ)^((if full then 7/2 else 599/200)+ε))) ∧
    ∀ v : Input ℚ n p m, Promise 2 (buffers v) →
      Coverage q v (P.eval (Audit.Dense.binary (buffers v)))

theorem transfer (hε : 0 < ε) (hc : Synth.Contract ε f) : Transfer ε f := by
  obtain ⟨D,P,hD,H⟩ := hc
  refine ⟨D+240,polynomial P,by positivity,fun n p m full => ?_⟩
  obtain ⟨hq,Hq,hp⟩ := H n p m full
  refine ⟨?_,fun _ hv => cover hv hq hp⟩
  intro K _ _ v h hv
  let q := f n p m full
  have ha (x : Data n p m K) : Synth.Answers full x (q.run h x) q.longest := by
    obtain ⟨hr,hw,_,hs⟩ := Hq K x h
    exact ⟨hr,hw,hs⟩
  obtain ⟨hs,hw⟩ := launch_ok hv ha
  refine ⟨hs,(Nat.cast_le.mpr hw).trans ?_⟩
  have hN : (1:ℝ) ≤ extent n p m := by
    exact_mod_cast (show 1 ≤ extent n p m by unfold extent;omega)
  have he : (extent n p m:ℝ) ≤ (extent n p m:ℝ)^(9/4+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN (show (1:ℝ) ≤ 9/4+ε by linarith)
  have hm : 0 ≤ (width m:ℝ)^((if full then 7/2 else 599/200)+ε) := by positivity
  have hf := (Hq K (0 : Data n p m K) h).2.2.1
  unfold launchW
  push_cast
  dsimp only [q]
  linarith only [he,hm,hf]

end Rank2.UniformDense
