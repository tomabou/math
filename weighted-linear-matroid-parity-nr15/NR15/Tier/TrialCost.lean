import NR15.Tier.Predecessor
import NR15.Tier.BlockCost

/-! Charge an actual bounded-variable-cost search to the exact distance
plus one. The cap supplied as a parameter is only the word length. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR53.Doubling

variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def testTime (n b t : ℕ) : ℝ := (n:ℝ)*capTime b t

def linkTime (n b d : ℕ) : ℝ := (n:ℝ)*((d:ℝ)*b)

theorem test_pos {n b : ℕ} (p : 0 < n) (q : 0 < b) (t : ℕ) :
    1 ≤ testTime n b t := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast p
  have c : (1:ℝ) ≤ b := by exact_mod_cast q
  exact one_le_mul_of_one_le_of_one_le a (c.trans (line _ _))

theorem test_le {d : ℕ} (h : 0 < d) (n b : ℕ) :
    testTime n b (ceiling d) ≤ 3 * linkTime n b d := by
  have a : (ceiling d:ℝ) + 1 ≤ 3 * d := by
    exact_mod_cast (show ceiling d+1 ≤ 3*d by have := ceiling_le h; omega)
  unfold testTime capTime linkTime
  calc
    _ ≤ (n:ℝ) * (3 * d * b) := by gcongr
    _ = _ := by ring

theorem round_bound (n b k : ℕ) :
    roundUp (testTime n b) k ≤ (n:ℝ)*((2*((2:ℝ)^k-1))*b) := by
  induction k with
  | zero => simp [roundUp]
  | succ k ih =>
    rw [round_next]
    apply le_trans (add_le_add ih le_rfl)
    unfold testTime capTime
    push_cast
    have a : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a
      (Nat.cast_nonneg b)) (Nat.cast_nonneg n)]

theorem rising_bound {d : ℕ} (h : 0 < d) (n b : ℕ) :
    risingCost (testTime n b) d ≤ 8 * linkTime n b d := by
  apply (round_bound n b (stop d+1)).trans
  have a : (2:ℝ)^stop d ≤ 2*d := by exact_mod_cast ceiling_le h
  have c : 2*((2:ℝ)^(stop d+1)-1) ≤ 8*d := by rw [pow_succ]; linarith
  calc
    _ ≤ (n:ℝ) * (8 * d * b) := by gcongr
    _ = _ := by unfold linkTime; ring

abbrev TrialArg := ((Grid Bool × Grid ℕ) × ℕ × ℕ) × ℕ

theorem paid_trial (a : I → Grid Bool) (A : I → Grid ℕ) (n b i t : I → ℕ)
    (p : ∀ u, i u < n u) (q : ∀ u, 0 < b u) :
    Paid F (fun u => (((a u,A u),b u,i u),t u))
      (fun u => trial (a u) (A u) (b u) (i u) (t u))
      (fun u => testTime (n u) (b u) (t u)) := by
  let x := fun u => (((a u,A u),b u,i u),t u)
  let T := fun u => testTime (n u) (b u) (t u)
  let U := fun u => capTime (b u) (t u)
  have h : Budget T := fun u => test_pos (Nat.zero_lt_of_lt (p u)) (q u) _
  have g : Budget U := fun u => (Budget.of_nat q u).trans (line _ _)
  let f := fun u j => capped (a u) (A u) (b u) (i u) j (t u)
  let s := fun u => minimum (f u) (t u)
  have c : Paid F x (fun u => s u (i u)) T := by
    apply Paid.loop (s := s) h g 1 _ Paid.input.fst.snd.snd
      ((show Fixed F (fun z : TrialArg => (z.2+1,(0:ℕ))) by circuit).paid _ h)
    · let y := fun v : Tick i => ((x v.1,v.2.val),s v.1 v.2.val)
      have w : Budget (fun v : Tick i => U v.1) := fun v => g _
      let r := Paid.input (F := F) (a := y) (T := fun v => U v.1)
      have k : Fixed F (fun z : (TrialArg × ℕ) × Link =>
          (z.1.1.1.1,z.1.1.1.2,z.1.2,z.1.1.2)) := by circuit
      have m := (k.paid y w).seq (paid_cap _ _ _ _ _ _ (fun v => q v.1))
      exact (r.snd.pair (m.pair r.fst.snd)).thenFixed
        (show Fixed F (fun z : Link × ℕ × ℕ => update z.1 z.2.1 z.2.2) by circuit) w
    · intro u
      simp only [T,testTime,Nat.cast_one,one_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p u).le) (g.nonneg u)
  exact (Paid.input.fst.snd.snd.pair c).thenFixed
    (show Fixed F (fun z : ℕ × Link => if z.1 = 0 then (0,0) else z.2) by circuit) h

end NR15.Tier.Compare
