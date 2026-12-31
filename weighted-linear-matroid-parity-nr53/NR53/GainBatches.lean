import NR53.Schedule

/-! Each filled batch pays from actual additions. A partially filled batch has a distinct shortest length. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset
variable {F : Type} [Field F] {p r q t L P : ℕ} {A : Mat F r p}
  {B J K : Selection p} {S T : Selection r}

theorem Tour.acceptance (a : Tour A B L P J S K T q t) {e : ℕ}
    (lo : Lower A J S e) (er : e ≤ r+1) :
    q + J.card + harmonic P (e-1) ≤ K.card + harmonic P r := by
  induction a generalizing e with
  | done =>
    simpa only [zero_add] using Nat.add_le_add_left
      (harmonic_mono P (by omega : e-1 ≤ r)) _
  | @step J K H S T U d v q t near w filled tail ih =>
    have ed := w.lower_le lo
    have dr : d+1 ≤ r := by
      have m := Nat.mul_le_mul_right (d+1) w.count
      rw [Nat.one_mul] at m
      exact m.trans w.width.2.2
    have le := harmonic_mono P (show e-1 ≤ d-1 by omega)
    have gain := w.ends.2.2.1
    by_cases f : size P d ≤ v
    · have := ih w.persists (by omega)
      omega
    have c := w.count
    have e : size P d = P/d := by unfold size at *; omega
    have l := (Nat.le_self_pow (by decide : 2 ≠ 0) (size P d))
    have hx := ih (filled.resolve_left (fun a => f (l.trans a))) (by omega)
    rw [Nat.add_sub_cancel,← harmonic_increment P w.pos] at hx
    omega

theorem Tour.gain_price (a : Tour A B L P J S K T q t) :
    q ≤ K.card-J.card + 3*P*logFactor r := by
  have h := a.acceptance (e:=0) (fun _ _ _ => Nat.zero_le _) (Nat.zero_le _)
  have u := harmonic_bound P r
  omega

end NR53.Ordinary
