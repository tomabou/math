import Rank2.PivotLocal.Rates

/-! Choose the code and charge it at one of the three scales of the schedule. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}
  {δ ε : ℝ} {C Q r i j l B : ℕ} {D₀ : ℝ}

def Core (d n p m Q : ℕ) (δ D : ℝ) (P : ℕ[X]) :=
  ∀ k : ℕ, 0 < k → k^7 ≤ (Q+4)^400 * width m →
    ∃ (q : Local.Improve.Step d n p m) (t : ℕ),
      Local.Improve.Wins q k t P ∧
      (t:ℝ) ≤ D*(width m:ℝ)^δ*((width m:ℝ)^2+width m*(k:ℝ)^9)

def tax (G C : ℕ) (P : ℕ[X]) (i j d m r a : ℕ) :=
  Team.peak d m (r^j) (r^(j+1)) (C*(r^j*r^j)) (G*(4*r^(j+1))) (r^(j+2)) (r^i) a P

theorem pass (sup : Supplies Q C G δ) (core : Core d n p m Q δ D₀ P)
    (hn : n ≤ 4*width m) (hp : p ≤ 4*width m)
    (hδ : 0 < δ) (hD : 0 < D₀)
    (B i j a b l : ℕ) (hi : i*7 ≤ 400) (hj : 200 ≤ j) (hj' : j ≤ 225)
    (hw : i*4+1 ≤ j) (hm : b+i*2 = 400) (ha : a+l ≤ 1198)
    (hl : 800 ≤ l) (hc : 400+i*9 ≤ l) (hf : j*4 ≤ l) :
    let r := Scale.radius Q m
    ∃ (W : Walk d n p m) (t : ℕ),
      Rapid d n p m (B*r^a) (100*r^b) (B*r^a+1) t (tax G C P i j d m r) W ∧
      (t:ℝ) ≤ Rates.factor B C D₀ * Rates.base r 1198 δ := by
  let r := Scale.radius Q m
  have hr : Q ≤ r := Scale.big ..
  have hq := sup.large.trans hr
  have hu : 1 ≤ r := Scale.unit ..
  have hu' : 1 ≤ (r:ℝ) := by exact_mod_cast hu
  have hlen : 4*width m ≤ r^400 := Scale.length ..
  have hs : 4*width m ≤ r^j*r^j := by
    rw [← pow_add]
    exact hlen.trans (Nat.pow_le_pow_right hu (by omega))
  have hwidth : width m ≤ r^400 := by omega
  have hs' : 64*(r^i)^4*2 ≤ r^j := by
    rw [← pow_mul,mul_comm 64,mul_assoc]
    apply le_trans _ (Nat.pow_le_pow_right hu hw)
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hk : (r^i)^7 ≤ (Q+4)^400 * width m := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hu hi).trans (Scale.bound Q m)
  have hout : 100*m ≤ 100*r^b*(r^i)^2 := by
    rw [mul_assoc,← pow_mul,← pow_add,hm]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left ..) hwidth)
  obtain ⟨c⟩ := sup.rig hr hj hj'
  obtain ⟨q,t,ht,ht'⟩ := core _ (pow_pos hu _) hk
  have hh : Fintype.card (Line m) ≤ r^j*r^j := by rw [line_size]; unfold width at hs; omega
  let u : Team d n p m (r^j) (r^(j+1)) (thinCost C (r^j) δ) (C*(r^j*r^j))
      (G*(4*r^(j+1))) (r^(j+2)) (r^i) t P :=
    ⟨c,by rw [Fintype.card_fin];exact hn.trans hs,
      by rw [Fintype.card_fin];exact hp.trans hs,hh,hs',q,ht⟩
  exact ⟨_,_,u.rapid (pow_pos hu _) hout, Rates.phase hu' hδ hD ha
    (Rates.core_cost hu' hδ hD hwidth hl hc ht') (Rates.thin_cost hu' hδ hj' hf C) B⟩

end Rank2.PivotLocal
