import FastLDMI.Blocking.Refresh

/-! Cursors admit one common price, chosen in hindsight. The price
is an analysis parameter and is never used to control an execution. -/

namespace FastLDMI.Blocking.Root
open MM

namespace Refresh
variable {K : Type} [Field K] [DecidableEq K] {m n k P : ℕ}

theorem scan_le (b : Buffer K m n k) (live : Flags m) (t : Tails m n) (j : Fin n)
    (hP : 100*(k+1) ≤ P) :
    (scan b live t j).cost + 3 + P*((scan b live t j).value.length) + 12 ≤ P*((t j).length+1) := by
  have h := test.scan_le (b,live,j) (t j)
  have l := test.scan_length (b,live,j) (t j)
  rw [test_work] at h
  have h' := h.trans (Nat.mul_le_mul_right _ (show 43+k*53+7 ≤ P-21 by omega))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub,Nat.sub_mul,Nat.sub_mul] at h'
  unfold scan
  simp only
  have le := Nat.mul_le_mul_left P l
  have lo := Nat.mul_le_mul_right (t j).length (show 21 ≤ P by omega)
  have ln := Nat.mul_le_mul_right (test.scan (b,live,j) (t j)).value.length (show 21 ≤ P by omega)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem run_le (b : Buffer K m n k) (live : Flags m) (t : Tails m n)
    (hP : 100*(k+1) ≤ P) :
    (run b live t).cost + P * credit (run b live t).value.1 ≤
      P * (credit t + n + 1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => scan_le b live t j hP
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,Nat.mul_one] at h
  simp only [run,tabulate_vary,Term.run_eq,flags_work,credit,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Nat.mul_add P _ 1,Nat.mul_one]
  omega

end Refresh
end FastLDMI.Blocking.Root
