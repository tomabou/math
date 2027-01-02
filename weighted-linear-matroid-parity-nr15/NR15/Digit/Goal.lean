import NR53.TieLabPairRun
import NR53.InitLabReadAudit
import NR15.Digit.Publish

/-!
A statement with the requested row exponent on the unmodified external
representation. All logical witnesses to invariants are outside the data.
-/
set_option autoImplicit false
noncomputable section
namespace NR15
open NR53 NR53.Paired NR53.Phase Finset Matrix
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ} {r p W : ℕ}

/-- Select original pair numbers of maximum total weight subject to
linear independence of their original columns. The time bound includes
input rearrangement and writing the Boolean answer. -/
def Goal (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
  ∃ (program : Flow F (Data F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
    ∃! result : Mem Bool × ℕ,
      program.Returns (data A w π) result.1 result.2 ∧
      program.Audited 0 (data A w π) ∧
      let J := univ.filter (fun i : Fin p => result.1 i.val)
      let columns (K : Finset (Fin p)) :=
        A.submatrix id (fun j : ↥K × Bool => π (j.1.val, j.2))
      (columns J).rank = 2 * J.card ∧
      (∀ K : Finset (Fin p), (columns K).rank = 2 * K.card →
        ∑ i ∈ K, w i ≤ ∑ i ∈ J, w i) ∧
      (∀ i : ℕ, p ≤ i → result.1 i = false) ∧
      if r = 0 ∨ n = 0 then
        result.2 ≤ C ∧ J = ∅ ∧ result.1 = (fun _ => false)
      else
        (result.2 : ℝ) ≤ (C : ℝ) * (n : ℝ) * (r : ℝ) ^ ((3 : ℝ)/2 + ε) *
          (logFactor (n + r) : ℝ)^d * (logFactor W : ℝ)

theorem within_start {C D d t b : ℕ} (a : 0 < ε) (v : Within (ε-1/6) C d r p W t)
    (u : b ≤ D*cells r p) : Within (ε-1/6) (C+4*D) d r p W (b+t) := by
  unfold Within at v ⊢
  split
  next e =>
    rw [ite_eq_left e] at v
    have l : cells r p = 1 := by
      rcases e with h|h <;> simp [cells,h]
    rw [l,mul_one] at u
    omega
  next e =>
    rw [ite_eq_right e] at v
    have x : 0 < r := by omega
    have y : 0 < p := by omega
    have l : cells r p ≤ 4*(2*p)*r := by
      rw [cells,ite_eq_left x,ite_eq_left y]
      refine (Nat.mul_le_mul (show r+1 ≤ 2*r by omega)
        (show 2*p+1 ≤ 2*(2*p) by omega)).trans_eq ?_
      ring
    have h : (b:ℝ) ≤ D*(4*(2*p)*r:ℝ) := by exact_mod_cast u.trans (Nat.mul_le_mul_left D l)
    have q : (r:ℝ) ≤ (r:ℝ)^((5:ℝ)/3+(ε-1/6)) :=
      Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr x) (by linarith)
    have f : (1:ℝ) ≤ (logFactor (2*p+r):ℝ)^d :=
      one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _))
    have g : (1:ℝ) ≤ logFactor W := Nat.one_le_cast.mpr (logFactor_pos _)
    have k := (q.trans (le_mul_of_one_le_right (by positivity) f)).trans
      (le_mul_of_one_le_right (by positivity) g)
    have w := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left k (show 0 ≤ 4*(2*(p:ℝ)) by positivity))
      (Nat.cast_nonneg (α:=ℝ) D)
    rw [Nat.cast_add]
    apply (add_le_add (h.trans w) v).trans_eq
    push_cast
    ring

theorem Digit.Published.goal (g : Digit.Published F ε) (h : 0 < ε) : Goal F ε := by
  obtain ⟨s,C,d,hC,u⟩ := g
  obtain ⟨B,q,ready⟩ := charged_arrange F
  refine ⟨.seq (.core q) (Flow.materialize s),C+4*B,d,by omega,?_⟩
  intro r p n A w π W hw
  let x := data A w π
  obtain ⟨y,t,e,v,fee,output⟩ := u (arrange x) W (input_bound A w π hw)
  have run := arranged_run q (Flow.materialize s) x (ready x).1 e
  obtain ⟨rank,best⟩ := input_correct A w π y v
  have final := within_start (r:=r) (p:=p) h fee (ready x).2
  refine ⟨(y,(q.run x).2+t),⟨run, run.audited, rank, best, ?_, ?_⟩,
    fun _ l => Prod.ext (Flow.unique l.1 run).1 (Flow.unique l.1 run).2⟩
  change y = tab false (if 0 < r then p else 0) _ at output
  · intro i hi
    change y i = false
    rw [output]
    simp [tab, show ¬ i < (if 0 < r then p else 0) by split <;> omega]
  have size := pair_count π
  unfold Within at final
  by_cases zero : r = 0 ∨ n = 0
  · rw [ite_eq_left zero]
    rw [ite_eq_left (show r = 0 ∨ p = 0 by omega)] at final
    have empty : y = (fun _ => false) := by
      change y = tab false (if 0 < r then p else 0) _ at output
      rw [output, show (if 0 < r then p else 0) = 0 by split <;> omega]
      funext i
      simp [tab]
    exact ⟨final, by simp [empty], empty⟩
  rw [ite_eq_right zero]
  rw [ite_eq_right (show ¬ (r = 0 ∨ p = 0) by omega),Digit.exponent_eq] at final
  simpa only [size,Nat.cast_mul,Nat.cast_ofNat] using final

theorem Digit.Solver.goal (s : Digit.Solver F ε) (h : 0 < ε) : Goal F ε :=
  (s.publish h).goal h

end NR15
