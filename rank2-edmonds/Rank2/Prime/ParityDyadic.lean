import Rank2.Prime.ParityBranch
import Rank2.Prime.ParityPeak
import Rank2.Prepare

/-! Construct a field-independent program for each dyadic envelope and each
actual number of labels. Work is dominated by the already analyzed elimination
recurrence, which allows four children whereas this construction uses two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Polynomial Elim

variable {w u : ℕ → ℕ} {P : ℕ[X]} {C G m n : ℕ} {e : ℝ}

def familyWork (w u : ℕ → ℕ) (n : ℕ) := w n + u n

theorem engines {I J : Type} [Fintype I] [Fintype J] (hw : SquareTable w C)
    (hu : GaussTable u G) (hn : 0 < n) (hi : Fintype.card (Pair I) ≤ n)
    (hj : Fintype.card (Pair J) ≤ n) :
    ∃ E : Engines I J, Works E n (w n) (u n) (C*n) (G*(4*n)) := by
  obtain ⟨aa,ha⟩ := hw n hn _ _ _ hi hi hi
  obtain ⟨ab,hb⟩ := hw n hn _ _ _ hi hj hi
  obtain ⟨ba,hc⟩ := hw n hn _ _ _ hj hi hi
  obtain ⟨bb,hd⟩ := hw n hn _ _ _ hj hj hi
  obtain ⟨q,hq⟩ := hu n hn _ _ hi hi
  exact ⟨⟨aa,ab,ba,bb,q⟩,hn,hi,hj,ha,hb,hc,hd,hq⟩

theorem dyadic (hw : SquareTable w C) (hu : GaussTable u G) (hp : Ceiling C G P)
    (k m : ℕ) (hm : m ≤ 2^k) :
    ∃ q : Decide (Fin m), ∀ N b, 2^k ≤ N →
      Solves q (recurrence (familyWork w u) k) N b (P.eval (N+b)) := by
  induction k generalizing m with
  | zero =>
    have hT : Subsingleton (Fin m) :=
      Fintype.card_le_one_iff_subsingleton.mp ((Fintype.card_fin m).le.trans hm)
    refine ⟨atomCode _,fun N b _ K _ _ g H c hh => ?_⟩
    obtain ⟨s,hs,hd⟩ := atom_ok hh
    exact ⟨s,hs.weaken le_rfl (Nat.zero_le _),hd⟩
  | succ k ih =>
    let i := m / 2
    let j := m - i
    let n : ℕ := 2^(k+1)
    have hn : 0 < n := by unfold n; positivity
    have he : i+j=m := by unfold j i; omega
    let f := finSumFinEquiv.trans (finCongr he)
    have h₀ : i ≤ 2^k := by unfold i; rw [pow_succ] at hm; omega
    have h₁ : j ≤ 2^k := by unfold j i; rw [pow_succ] at hm; omega
    have hi : Fintype.card (Pair (Fin i)) ≤ n := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ h₀).trans (pow_succ 2 k).ge
    have hj : Fintype.card (Pair (Fin j)) ≤ n := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ h₁).trans (pow_succ 2 k).ge
    obtain ⟨E,hE⟩ := engines hw hu hn hi hj
    obtain ⟨l,hl⟩ := ih _ h₀
    obtain ⟨r,hr⟩ := ih _ h₁
    refine ⟨branch E f l r,fun N b hN => ?_⟩
    have hk : 2^k ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)).trans hN
    have hs := branch_ok hE (hp n N b hN) (hl N b hk) (hr N b hk) f
    refine hs.weaken ?_ le_rfl
    rw [recurrence]
    change 2*recurrence _ k + 171*(n*n) + 6*w n + u n ≤
      4*recurrence _ k + 520*(n*n) + 24*(w n+u n) + 3
    omega

theorem family_bound (he : 2 < e) (hw : ∀ n, (w n:ℝ) ≤ C*(n:ℝ)^e)
    {D : ℝ} (hu : ∀ n, (u n:ℝ) ≤ D*(n:ℝ)^e) :
    ∃ A : ℝ, 0 < A ∧ ∀ k, (recurrence (familyWork w u) k:ℝ) ≤ A*((2:ℝ)^k)^e := by
  apply recurrence_bound (C := C + ⌈D⌉₊) he
  intro n
  rw [familyWork,Nat.cast_add,Nat.cast_add,add_mul]
  exact add_le_add (hw n) ((hu n).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil D) (by positivity)))

def Search (e : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ m, ∃ (q : Decide (Fin m)) (w : ℕ),
    (∀ N b, 2 * width m ≤ N → Solves q w N b (P.eval (N+b))) ∧
    (w:ℝ) ≤ D*(width m:ℝ)^e

theorem search (he : 2 < e) (hm : MM.Speed 1 1 1 e) : Search e := by
  obtain ⟨C,w,hw,h₀⟩ := table hm
  obtain ⟨G,D,u,_,hu,h₁⟩ := gauss_table (speed_of_square he hm)
  obtain ⟨P,hP⟩ := ceiling C G
  obtain ⟨A,hA,h₂⟩ := family_bound he h₀ h₁
  refine ⟨A*(2:ℝ)^e,P,by positivity,fun m => ?_⟩
  let k := Nat.log 2 (width m) + 1
  have h : 0 < width m := by unfold width; omega
  have hl : m ≤ 2^k := (show m ≤ width m by unfold width; omega).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hh : 2^k ≤ 2 * width m := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 h.ne')
  obtain ⟨q,hq⟩ := dyadic hw hu hP k m hl
  refine ⟨q,_,fun N b hN => hq N b (hh.trans hN),(h₂ k).trans ?_⟩
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh) (by linarith)) hA.le

end Rank2.Parity

