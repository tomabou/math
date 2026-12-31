import NR53.PaidLoop

/-! Converting the elementary array bounds into uniform composite bounds. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {X Y F : Type} [Field F] [DecidableEq F]
variable {a : I → X} {T U : I → ℝ}

theorem Budget.nonneg (ht : Budget T) (i : I) : 0 ≤ T i := zero_le_one.trans (ht i)

theorem Budget.grow (ht : Budget T) (le : ∀ i, T i ≤ U i) : Budget U :=
  fun i => (ht i).trans (le _)

theorem Budget.mul (ht : Budget T) (hu : Budget U) :
    Budget (fun i => T i * U i) := fun i => one_le_mul_of_one_le_of_one_le (ht i) (hu i)

theorem Budget.pow (ht : Budget T) {s : ℝ} (hs : 0 ≤ s) :
    Budget (fun i => T i ^ s) := fun i => Real.one_le_rpow (ht i) hs

theorem Budget.of_nat {n : I → ℕ} (hn : ∀ i, 0 < n i) :
    Budget (fun i => (n i : ℝ)) := fun i => by dsimp only; exact_mod_cast hn i

theorem Budget.pull (ht : Budget T) {J : Type*} (j : J → I) :
    Budget (fun i => T (j i)) := fun i => ht (j i)

theorem Fixed.payRect {n m : X → ℕ} {f : (X × ℕ) × ℕ → F}
    (hn : Fixed F n) (hm : Fixed F m) (hf : Fixed F f)
    (a : I → X) (ht : Budget T) (le : ∀ i,
      (n (a i) : ℝ) ≤ T i ∧ (m (a i) : ℝ) ≤ T i ∧ (n (a i) : ℝ) * m (a i) ≤ T i) :
    Paid F a (fun i => NR53.rectangle (n (a i)) (m (a i))
      (fun j k => f ((a i,j),k))) T := by
  obtain ⟨C,h⟩ := Fixed.rectangle hn hm hf
  apply h.paid a (C*4)
  intro i
  obtain ⟨l,r,mul⟩ := le i
  push_cast
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [ht i]

theorem Fixed.payTab {n : X → ℕ} {base : X → Y} {f : X × ℕ → Y}
    (hn : Fixed F n) (hb : Fixed F base) (hf : Fixed F f)
    (a : I → X) (ht : Budget T) (le : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => NR53.tab (base (a i)) (n (a i))
      (fun j => f (a i,j))) T := by
  apply Paid.tabulate ht (U := fun _ => 1) (fun _ => le_rfl) 1
    (by simpa using le) (hn.paid a ht) (hb.paid a ht)
  exact hf.paid _ (fun _ => le_rfl)

theorem box_le {n m b t : ℕ} {u : ℝ}
    (hb : 0 < b) (ht : 0 < t) (hn : n ≤ b) (hm : m ≤ t)
    (bound : (b : ℝ) * t ≤ u) :
    (n : ℝ) ≤ u ∧ (m : ℝ) ≤ u ∧ (n : ℝ)*m ≤ u := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨(Nat.cast_le.mpr hn).trans ((le_mul_of_one_le_right (by positivity) ht').trans bound),
    (Nat.cast_le.mpr hm).trans ((le_mul_of_one_le_left (by positivity) hb').trans bound),?_⟩
  exact (mul_le_mul (Nat.cast_le.mpr hn) (Nat.cast_le.mpr hm)
      (by positivity) (by positivity)).trans bound

theorem pow_cover {s : ℝ} {n : ℕ} (hn : 0 < n) (hs : 2 ≤ s) :
    (n:ℝ) * n ≤ (n:ℝ)^s := by
  rw [← sq,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs

end NR53
