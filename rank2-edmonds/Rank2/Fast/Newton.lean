import Rank2.Fast.Low

/-! Successive approximations to a series inverse with fixed storage
capacity. Precision doubles, and the common scale grows only linearly
in the precision. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}
open Code

abbrev SeriesIn (d n : ℕ) := Both (Point d) (Point n)
abbrev InvProc (d n : ℕ) := Code (SeriesIn d n) (Point n)

def second (d n : ℕ) : Code (Both (Args d n) (Point n)) (Args d n) :=
  .pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .snd)) .snd)

def step (f : Conv d n) : Code (Args d n) (Point n) :=
  ((lower f).seq (adjust n)).keep ((second d n).seq (lower f))

def deepen (f : Conv d n) (q : InvProc d n) : InvProc d n :=
  q.keep ((.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
    Code (Both (SeriesIn d n) (Point n)) (Args d n)).seq (step f))

def seed (d n : ℕ) : InvProc d n := .tab fun i => .lit (decide (i.val = 0))

def sizeB (n h j : ℕ) := (h+2*n+2)*(j-1)
def ambient (n h : ℕ) := (h+2*n+2)*(n+1)
def invBits (P : ℕ[X]) (b n h : ℕ) :=
  P.eval (b+n+(ambient n h+2)) + ambient n h + 12
def invTime (n w t : ℕ) := n*3 + t*(2*w+16*n)

variable {f : Conv d n} {z : Fin d → K} [DecidableEq K]

theorem gain_le (h n i : ℕ) (hi : i ≤ n) :
    h + sizeB n h i + n + 2 ≤ ambient n h := by
  unfold sizeB ambient
  have hu := Nat.mul_le_mul_left (h+2*n+2) (show i-1 ≤ n by omega)
  rw [Nat.mul_succ]
  omega

theorem step_ok (hf : Multiplies f w P) (hz : Stage.Alphabet g b z)
    (hp : Packed g h p) (hq : Packed g (sizeB n h i) q) (hi : i ≤ n) :
    Meets ((step f).run (height g) (z,vec n p,vec n q)) (vec n (improve n p q))
      (2*w+16*n) (invBits P b n h) := by
  let H := ambient n h
  have hc : h + sizeB n h i + n + 2 ≤ H := gain_le _ _ _ hi
  have h₀ := hq.mono (show sizeB n h i ≤ H by omega)
  have hw := lower_ok hf hz (hp.mono (show h ≤ H by omega)) h₀
  have ha := hp.low_product hq n
  have h₁ := adjust_ok ha n
  have h₂ := lower_ok hf hz h₀ ((ha.diff.cut n).mono hc)
  let x : Args d n K := (z,vec n p,vec n q)
  let y := vec n (cut n (1+1-cut n (p*q)))
  have hs : Meets ((second d n).run (height g) (x,y)) (z,vec n q,y) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (keep_meets (seq_meets hw h₁) (seq_meets hs h₂)).weaken
    (by omega) (by unfold invBits; unfold H at *; omega)

def Approximates (q : InvProc d n) (w t : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (p : K[X]), Stage.Alphabet g b z → Packed g h p → p.coeff 0 = 1 →
    ∃ r, Meets (q.run (height g) (z,vec n p)) (vec n r) (invTime n w t)
          (invBits P b n h) ∧ Packed g (sizeB n h (2^t)) r ∧ Agree (2^t) (p*r) 1

theorem seed_ok (d n w : ℕ) (P : ℕ[X]) : Approximates (seed d n) w 0 P := by
  intro K _ _ g b h z p _ _ hp
  let x : SeriesIn d n K := (z,vec n p)
  have he (i : Fin n) : Meets
      ((.lit (decide (i.val = 0)) : Code (SeriesIn d n) _).run (height g) x)
      (vec n (1 : K[X]) i) 1 2 := by
    by_cases hi : i.val = 0
    · simpa [vec,hi] using (Cell.one g (A := SeriesIn d n) x).1
    · simpa [vec,hi,coeff_one] using (Cell.zero g (A := SeriesIn d n) x).1
  have hh := Code.tab_meets he
  rw [Fintype.card_fin] at hh
  refine ⟨1,hh.weaken (by simp [invTime]) (by unfold invBits; omega),
    (packed_one _).mono (Nat.zero_le _),?_⟩
  intro i hi
  simp only [pow_zero] at hi
  simp [show i = 0 by omega,hp]

theorem deepen_ok {a : InvProc d n} (hf : Multiplies f w P)
    (ha : Approximates a w t P) (ht : 2^(t+1) ≤ n) : Approximates (deepen f a) w (t+1) P := by
  intro K _ _ g b h z p hz hp hc
  obtain ⟨r,hr,hb,hi⟩ := ha K g b h z p hz hp hc
  have h₁ : (2:ℕ)^t ≤ n := (Nat.pow_le_pow_right (by decide) (Nat.le_succ t)).trans ht
  have hw := step_ok hf hz hp hb h₁
  let x : SeriesIn d n K := (z,vec n p)
  have he : Meets ((.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd) :
      Code (Both (SeriesIn d n) (Point n)) (Args d n)).run (height g) (x,vec n r))
      (z,vec n p,vec n r) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨improve n p r,(keep_meets hr (seq_meets he hw)).weaken
    (by unfold invTime; rw [Nat.succ_mul t]; omega) (by omega),(hp.improve hb n).mono ?_,?_⟩
  · unfold sizeB
    have h₀ : 1 ≤ (2:ℕ)^t := one_le_pow₀ (by decide)
    have hu : 2^(t+1)-1 = (2^t-1)+(2^t-1)+1 := by rw [pow_succ']; omega
    rw [hu,Nat.mul_succ,Nat.mul_add]
    omega
  · have h₂ := agree_double hi
    rw [pow_succ'] at ht ⊢
    refine Agree.trans (Agree.mul_left ?_ p) h₂
    apply ((agree_cut n _).mono ht).trans
    apply Agree.mul_left
    apply ((agree_cut n _).mono ht).trans
    exact ((agree_cut n _).mono ht).sub_right _

theorem newton (hf : Multiplies f w P) (ht : 2^t ≤ n) :
    ∃ a : InvProc d n, Approximates a w t P := by
  induction t with
  | zero => exact ⟨_,seed_ok _ _ _ _⟩
  | succ t ih =>
    obtain ⟨a,ha⟩ := ih ((Nat.pow_le_pow_right (by decide) (Nat.le_succ t)).trans ht)
    exact ⟨_,deepen_ok hf ha ht⟩

end Rank2.Fast

