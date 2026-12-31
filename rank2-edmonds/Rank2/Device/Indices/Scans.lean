import Rank2.Device.Indices.Scope
import Rank2.Large.Sweep

/-! The saturated reads cover colour prices, the next round of labels,
ordinal owners, the directory and local predecessor counts. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 10000
namespace Rank2.Device.Indices
open Online Online.Address Large Large.Paint

variable {n x b d r q c Q m L : ℕ} {I E : Type}

structure Scan (b n x : ℕ) : Prop where
  value : x.size ≤ b
  loops : n.size ≤ b
  candidate : ∀ i ≤ n,
    let t := (capOnes (x-0) i).val
    (t+t+1).size ≤ b
  result : (readClamped n 0 x).val.1.size ≤ b
  fee : (readClamped n 0 x).work.size ≤ b

theorem scan (hn : n.size+7 ≤ b) (hx : x.size+1 ≤ b) : Scan b n x := by
  refine ⟨by omega,by omega,fun i _ => (cap_size x 0 i).2.trans hx,
    (clamped n 0 x).1.trans ?_,(clamped n 0 x).2.2.1.trans hn⟩
  exact max_le (Nat.zero_le _) (by omega)

/-- No correctness hypothesis on the actual ownership table.
All dimensions, including empty E, are permitted. -/
theorem owner [Numbered E] [Fintype E] (o : Owner n I E) (j : Slot n I) :
    Scan ((Fintype.card E).size+8) (Flow.digits (Numbered.size E)) (Numbered.serial (o j)) := by
  have hx := Nat.size_le_size (Numbered.serial_bound (o j))
  refine scan ?_ (by omega)
  rw [Numbered.size_card,Flow.digits]
  have h := (succ_size (Nat.log 2 (Fintype.card E))).trans
    (Nat.add_le_add_right (Nat.size_le_size (Nat.log_le_self _ _)) 1)
  omega

/-- Price rows have labels at most d. The next labels can be d+1. -/
theorem paint [DecidableEq E] (o : Owner n I E) (l : E → ℕ) (D : Finset E)
    (hl : ∀ i, l i ≤ d) :
    (∀ j, Scan (d.size+8) (d+1) (Paint.price o l d j)) ∧
    (∀ i, Scan (d.size+8) (d+1) (Paint.raise l D i)) := by
  have h : ∀ x ≤ d+1, Scan (d.size+8) (d+1) x := by
    intro x hx
    have hu := succ_size d
    have hv := Nat.size_le_size hx
    exact scan (by omega) (by omega)
  constructor
  · intro j
    refine h _ ?_
    unfold Paint.price
    cases o j with
    | none => exact Nat.le_succ _
    | some y => exact (hl y).trans (Nat.le_succ _)
  intro i
  apply h
  have := hl i
  unfold Paint.raise
  split <;> omega

theorem phase_depth (q : ℕ) (h : d ≤ 1+q^56+q^112) :
    d.size+8 ≤ 112*q.size+12 := by
  have ht := (Nat.size_le_size h).trans (add_size _ _)
  have hs := add_size 1 (q^56)
  rw [Nat.size_one] at hs
  have := pow_size q 56
  have := pow_size q 112
  omega

theorem pair_threshold (q : ℕ) :
    (2*q^398 + (3*q^2+1)*(2*q^288)).size ≤ 398*q.size+10 := by
  have h₁ := mul_size 2 (q^398)
  have h₂ := mul_size 3 (q^2)
  have h₃ := mul_size 2 (q^288)
  rw [show (2:ℕ).size = 2 from rfl] at h₁ h₃
  rw [show (3:ℕ).size = 2 from rfl] at h₂
  have h₄ := succ_size (3*q^2)
  have h₅ := mul_size (3*q^2+1) (2*q^288)
  have := pow_size q 2
  have := pow_size q 398
  have := pow_size q 288
  exact (add_size _ _).trans (by omega)

/-- Uniformly for every pass, every pair test, and the matrix scale
used by the colour solver. The exponent is applied to the eighth
power of the outer batch scale. -/
theorem survey (c Q : ℕ) (hm : m.size ≤ L+3) :
    let q := (Online.Batch.scale Q m).val ^ 8
    (∀ d ≤ 1 + q^56 + q^112, d.size+8 ≤ word c Q L) ∧
    (2*q^398 + (3*q^2+1)*(2*q^288)).size ≤ word c Q L ∧
    (q^403).size ≤ word c Q L := by
  intro q
  have hx : q.size ≤ 8*(max Q.size (m.size+1)+1)+1 :=
    (pow_size _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (batch_scale Q m)) _)
  unfold word
  exact ⟨fun _ hd => (phase_depth q hd).trans (by omega),
    (pair_threshold q).trans (by omega),(pow_size q 403).trans (by omega)⟩

/-- The four families of calls in the physical batch solver. The
relevant logical witnesses are predecessor counts, `Keys.Ready`,
`Numbered.serial`, and `Paint.Current.labels`, respectively. -/
structure Sources (m r b : ℕ) : Prop where
  localCount : ∀ n ≤ m, ∀ x ≤ m, Scan b n x
  directory : ∀ x ≤ m, Scan b (Fintype.card (Keys.Short r)*2) x
  owners : ∀ x : Option (Line m), Scan b (Flow.digits (Numbered.size (Line m)))
    (Numbered.serial x)
  price : ∀ d ≤ 1+(r^8)^56+(r^8)^112, ∀ x ≤ d+1, Scan b (d+1) x

theorem sources (hm : m.size ≤ L+3) (hb : word c Q L ≤ b) :
    Sources m (Online.Batch.scale Q m).val b := by
  let r := (Online.Batch.scale Q m).val
  have hr : r.size ≤ max Q.size (m.size+1)+1 := batch_scale _ _
  unfold word at hb
  constructor
  · intro n hn x hx
    have := Nat.size_le_size hn
    have := Nat.size_le_size hx
    exact scan (by omega) (by omega)
  · intro x hx
    have := Nat.size_le_size hx
    have hd := mul_size (r^2880) 2
    rw [show (2:ℕ).size = 2 from rfl] at hd
    have := pow_size r 2880
    change Scan b (Fintype.card (Keys.Short r)*2) x
    rw [Keys.size]
    exact scan (by omega) (by omega)
  · intro x
    have hl : (Fintype.card (Line m)).size ≤ m.size+2 := by
      rw [← (show span (Line m) = _ from line m)]
      exact product_size (Fin m) (Fin 2)
    have ht := Nat.size_le_size (Numbered.serial_bound x)
    refine scan ?_ (by omega)
    rw [Numbered.size_card,Flow.digits]
    have hu := (succ_size (Nat.log 2 (Fintype.card (Line m)))).trans
      (Nat.add_le_add_right (Nat.size_le_size (Nat.log_le_self _ _)) 1)
    omega
  · intro d hd x hx
    have h := phase_depth (r^8) hd
    have := pow_size r 8
    have hs := succ_size d
    have := Nat.size_le_size hx
    exact scan (by omega) (by omega)

end Rank2.Device.Indices
