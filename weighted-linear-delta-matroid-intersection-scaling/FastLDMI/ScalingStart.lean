import FastLDMI.ScalingRun

/-! # Finite executions for the two doubling loops -/

namespace FastLDMI.Scaling.Driver

open Task (Under)

variable {X : Type} {m n W : Nat}

def power (k : Nat) : Int := ((2^k : Nat) : Int)

@[simp] theorem power_zero : power 0 = 1 := rfl

theorem power_pos (k : Nat) : 0 < power k :=
  by
    have e : 0 < (2^k : Nat) := Nat.pow_pos (by decide)
    unfold power
    omega

theorem power_next (k : Nat) : power (k+1) = power k + power k := by
  simp only [power, Nat.pow_succ]
  omega

theorem power_half (k : Nat) : power (k+1) / 2 = power k := by
  rw [power_next]
  omega

def counter (n k : Nat) : Count := (n, power k, k)

theorem counting_true (hn : 0 < n) (k : Nat) :
    counting (counter n k) = true ↔ k < bits n := by
  simp only [counting, counter, power, decide_eq_true_eq]
  rw [← bits_test hn]
  omega

theorem counter_step (n k : Nat) :
    advanceCount (counter n k) = counter n (k+1) := by
  simp [advanceCount, counter, power_next]

theorem count_run (hn : 0 < n) {f k : Nat} (h : k + f = bits n) :
    Under countLoop (counter n k) (counter n (bits n)) (13 + 44 * f) := by
  unfold countLoop
  induction f generalizing k with
  | zero =>
    have e : counting (counter n k) = false := by
      rw [← Bool.not_eq_true, counting_true hn]
      omega
    have t := Under.stop countingCode advanceCountCode.run e
    simp only [Nat.add_zero] at h
    rw [h] at t ⊢
    exact t
  | succ f ih =>
    have e := (counting_true hn k).mpr (by omega)
    have u := advanceCountCode.done (counter n k)
    rw [counter_step] at u
    exact (Under.step e u (ih (k:=k+1) (by omega))).mono (by
      rw [counting_bound, advanceCount_bound]
      omega)

def amplified (n : Nat) (c : Fin m → Int) (i : Fin m) :=
  (amplify n (quota n) : Int) * c i

def reset (n : Nat) := (base (quota n) : Int)

theorem prepare_eq (x : X) (c : Fin m → Int) (n : Nat) :
    prepare ((x, (n : Int), c), counter n (bits n)) = ((x, reset n), amplified n c) := by
  simp [prepare, counter, reset, base, quota]
  funext i
  simp [amplified, amplify, base, quota]

theorem prep_run (x : X) (c : Fin m → Int) (hn : 0 < n) :
    Under (prep X m) (x, n, c) ((x, reset n), amplified n c)
      (123 + 44 * bits n + 35 * m) := by
  have h := count_run hn (k:=0) (f:=bits n) (by omega)
  have z := ((startCountCode X m).done (x,n,c)).seq h
  have u := (prepareCode X m).done ((x,n,c), counter n (bits n))
  rw [prepare_eq] at u
  exact (z.save.seq u).mono (by rw [startCount_bound, prepare_bound]; omega)

theorem measuring_false (a : Fin m → Int) (d : Int) :
    measuring (a,d) = false ↔ ∀ i, Fits (a i) d := by
  simp [measuring, scanAnd_iff, Fits]

theorem measure_run (a : Fin m → Int) {k f : Nat}
    (h : ∀ i, Fits (a i) (power (k+f))) :
    ∃ b ≤ k+f, (∀ i, Fits (a i) (power b)) ∧
      Under (measureLoop m) (a, power k) (a, power b) ((22 + 55 * m) * (f+1)) := by
  unfold measureLoop
  induction f generalizing k with
  | zero =>
    simp only [Nat.add_zero] at h ⊢
    refine ⟨k, Nat.le_refl _, h, ?_⟩
    exact (Under.stop (measuringCode m) (advanceMeasureCode m).run
      ((measuring_false _ _).mpr h)).mono (by rw [measuring_bound]; omega)
  | succ f ih =>
    cases e : measuring (a, power k) with
    | false =>
      refine ⟨k, by omega, (measuring_false _ _).mp e, ?_⟩
      exact (Under.stop (measuringCode m) (advanceMeasureCode m).run e).mono (by
        rw [measuring_bound, Nat.mul_add, Nat.mul_one]
        omega)
    | true =>
      have eq : k+1+f = k+f.succ := by omega
      obtain ⟨b, eb, good, u⟩ := ih (k:=k+1) (by rw [eq]; exact h)
      have v := (advanceMeasureCode m).done (a,power k)
      have eq' : advanceMeasure (a, power k) = (a, power (k+1)) := by
        simp [advanceMeasure, power_next]
      rw [eq'] at v
      refine ⟨b, by omega, good, ?_⟩
      exact (Under.step e v u).mono (by
        rw [measuring_bound, advanceMeasure_bound, Nat.mul_succ _ (f.succ), Nat.succ_eq_add_one f]
        omega)

def signs (a : Fin m → Int) (k : Nat) : Fin m → Digit :=
  fun i => signDigit (a i) (power k)

theorem place_run (x : X) (l : Int) (a : Fin m → Int) {k : Nat}
    (h : ∀ i, Fits (a i) (power k)) :
    ∃ b ≤ k, (∀ i, Fits (a i) (power b)) ∧
      Under (place X m) ((x,l),a) ((x,l), power b, signs a b)
        (28 + 57*m + (22+55*m)*(k+1)) := by
  obtain ⟨b,eb,good,u⟩ := measure_run a (k:=0) (f:=k) (by simpa using h)
  have s := ((startMeasureCode X m).done ((x,l),a)).seq u
  have v := (initialTableCode X m).done (((x,l),a),(a,power b))
  refine ⟨b, by omega, good, ?_⟩
  exact (s.save.seq v).mono (by rw [startMeasure_bound, initialTable_bound]; omega)

end FastLDMI.Scaling.Driver
