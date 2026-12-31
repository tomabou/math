import Rank2.UniformElim.Leaf
import Rank2.UniformElim.Prices
import Rank2.UniformMM.Speed

/-! Dyadic recursion with the actual multiplication emitter at each node. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission

def Products (B : Config) (C : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ n, 0 < n → ∀ h w q, h ≤ n → w ≤ n → q ≤ n →
    let p := B.build n h w q
    MM.Valid p.code (f n) (C*n) ∧ p.work ≤ f n

variable {B : Config} {C n N h w : ℕ} {f : ℕ → ℕ} {s : ℝ}

theorem products_of_square (hp : UniformMM.Solves B C 1 1 1 s) :
    ∃ f, Products B C f ∧ ∀ n, (f n : ℝ) ≤ C*(n:ℝ)^s := by
  refine ⟨fun n => ⌊(C:ℝ)*(n:ℝ)^s⌋₊,?_,fun _ => Nat.floor_le (by positivity)⟩
  intro n hn h w q hi hj hk
  have he : MM.side n 1 = n := by simp [MM.side]
  obtain ⟨t,ht,hw⟩ := hp n hn h w q (hi.trans he.ge) (hj.trans he.ge) (hk.trans he.ge)
  have hc := Nat.le_floor hw
  exact ⟨ht.weaken ((Nat.le_add_left ..).trans hc) le_rfl,(Nat.le_add_right ..).trans hc⟩

theorem Products.kit_ok (hp : Products B C f) (hn : 0 < n)
    (hi : h ≤ n) (hj : w ≤ n) (hN : n ≤ N) :
    let k := kit B n h w
    k.Valid (f n) (C*N) ∧ (k.ij.work ≤ f n ∧ k.ii.work ≤ f n ∧ k.ji.work ≤ f n) := by
  obtain ⟨h₁,p₁⟩ := hp n hn h h w hi hi hj
  obtain ⟨h₂,p₂⟩ := hp n hn h w h hi hj hi
  obtain ⟨h₃,p₃⟩ := hp n hn w h h hj hi hi
  have hc := Nat.mul_le_mul_left C hN
  exact ⟨⟨h₁.weaken le_rfl hc,h₂.weaken le_rfl hc,h₃.weaken le_rfl hc⟩,p₁,p₂,p₃⟩

theorem dyadic_size (B : Config) (t : ℕ) : (tower B t).side = 2^t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [tower, next, ih, pow_succ, mul_two]

theorem dyadic_ok (hp : Products B C f) (t : ℕ) (hN : 2^t ≤ N) (b : ℕ) :
    let p := (tower B t).prog
    Elim.Correct p.code (Elim.recurrence f t) N b (C*N) ∧
    p.work ≤ 8*Elim.recurrence f t := by
  induction t with
  | zero =>
    refine ⟨leaf_ok,?_⟩
    exact (by decide : 53 ≤ 8*18)
  | succ t ih =>
    let m := (tower B t).side
    let n := m+m
    let p := (tower B t).prog
    have hm : m = 2^t := dyadic_size B t
    have hn : n = 2^(t+1) := by unfold n; rw [hm,pow_succ,mul_two]
    have hm' : m ≤ n := Nat.le_add_right ..
    have hn' : 0 < n := by rw [hn]; positivity
    have hnN := hn.le.trans hN
    obtain ⟨h₀,hg⟩ := ih (hm.ge.trans (hm'.trans hnN))
    obtain ⟨hk,hk'⟩ := hp.kit_ok hn' hm' hm' hnN
    obtain ⟨hl,hl'⟩ := hp.kit_ok hn' hm' le_rfl hnN
    let q := split (kit B n m m) p
    have h₁ := split_ok hk
      (show Bounds m m n N from ⟨hn',by simp [n],by simpa using hm',hnN⟩) h₀
    have h₂ := flip_correct h₁ hn' le_rfl hm'
    have h₃ := split_ok hl
      (show Bounds m n n N from ⟨hn',by simp [n],by simp,hnN⟩) h₂
    have h₄ := split_work (kit B n m m) p hn' le_rfl hm' hk'
    have h₅ := flip_work q hn' le_rfl hm'
    have h₆ := split_work (kit B n m n) (flip q) hn' le_rfl le_rfl hl'
    rw [tower, Elim.recurrence, ← hn]
    simp only [next, code_charge]
    refine ⟨h₃.weaken ?_,?_⟩
    · omega
    · change (split (kit B n m n) (flip q)).work + 4 ≤ _
      change q.work ≤ _ at h₄
      change p.work ≤ _ at hg
      have := Nat.mul_pos hn' hn'
      omega

end Rank2.UniformElim
