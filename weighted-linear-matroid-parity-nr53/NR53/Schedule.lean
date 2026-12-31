import NR53.Batch

/-! O.3. Endpoint-based amortization. Only the endpoints of *reflected*
blocks must meet the distance cap. A final crossing block can pay for a
search and skip reflection, even when it has several augmentations. -/
set_option autoImplicit false
namespace NR53.Ordinary
open Finset
variable {P d n v L : ℕ}

theorem harmonic_tail (hd : 0 < d) (h : (n+v)*d ≤ 2*L) :
    v*(d+1) + harmonic (4*L) n ≤ harmonic (4*L) (n+v) := by
  unfold harmonic
  rw [sum_range_add,add_comm]
  apply Nat.add_le_add_left
  rw [← smul_eq_mul,← card_range v,← sum_const,card_range]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n+i+1)).mpr
  have hh := Nat.mul_le_mul (by omega : n+i+1 ≤ n+v) (by omega : d+1 ≤ 2*d)
  rw [Nat.mul_comm]
  exact hh.trans (by rw [Nat.mul_left_comm]; omega)

theorem harmonic_mono (P : ℕ) {i j : ℕ} (h : i ≤ j) :
    harmonic P i ≤ harmonic P j := sum_le_sum_of_subset (range_mono h)

theorem harmonic_increment (P : ℕ) (hd : 0 < d) :
    harmonic P (d-1) + P/d = harmonic P d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp [harmonic,sum_range_succ]

variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {B J K H : Selection p} {S T U : Selection r}

theorem Window.lower_le (w : Window A J S K T d v) {e : ℕ}
    (h : Lower A J S e) : e ≤ d := by
  have u := endpoint_lower w.ends.1 w.ends.2.1.free h
  rw [w.ends.2.2.1,Nat.add_sub_cancel_left,w.distance_eq] at u
  exact Nat.le_of_mul_le_mul_left u w.count

/-- First and last bases, then charges for searches and for changed rows.
A partially filled block is allowed only once for its length. A full
block can be followed by any legal block (including the same length). -/
inductive Tour (A : Mat F r p) (B : Selection p) (L P : ℕ) :
    Selection p → Selection r → Selection p → Selection r → ℕ → ℕ → Prop where
  | done {J : Selection p} {S : Selection r} (x : Completed A J S) (near : distance B J ≤ L) :
      Tour A B L P J S J S 0 0
  | step {J K H : Selection p} {S T U : Selection r} {d v q t : ℕ} (near : distance B J ≤ L)
      (w : Window A J S K T d v)
      (filled : size P d ^ 2 ≤ v ∨ Lower A K T (d+1))
      (tail : Tour A B L P K T H U q t) :
      Tour A B L P J S H U (size P d + q) (v*(d+1) + t)

namespace Tour
variable {q t : ℕ}

theorem ends (h : Tour A B L P J S K T q t) :
    Completed A J S ∧ Completed A K T ∧ J.card ≤ K.card ∧
    T ⊆ S ∧ distance B J ≤ L ∧ distance B K ≤ L := by
  induction h with
  | done x near => exact ⟨x,x,le_rfl,subset_rfl,near,near⟩
  | step near w _ _ ih =>
    obtain ⟨x,_,eq,sub,_⟩ := w.ends
    exact ⟨x,ih.2.1,le_trans (by rw [eq]; omega) ih.2.2.1,
      ih.2.2.2.1.trans sub,near,ih.2.2.2.2.2⟩

theorem widths (h : Tour A B L P J S K T q t) :
    t ≤ harmonic (4*L) (K.card-J.card) := by
  induction h with
  | done => exact Nat.zero_le _
  | @step J K H S T U d v q t near w _ tail ih =>
    obtain ⟨x,y,le,_,_,a⟩ := tail.ends
    have goal := endpoint_lower w.ends.1 y.free w.shortest
    have tri := distance_triangle J B H
    rw [show distance J B = distance B J by unfold distance; omega] at tri
    have id : H.card-J.card = H.card-K.card + v := by have := w.ends.2.2.1; omega
    rw [id] at goal ⊢
    exact (Nat.add_le_add_left ih _).trans (harmonic_tail w.pos (goal.trans (by omega)))

theorem prices (h : Tour A B L P J S K T q t) {e : ℕ}
    (lo : Lower A J S e) (er : e ≤ r+1) :
    P*q + P*harmonic P (e-1) ≤ 2*t + P*harmonic P r := by
  induction h generalizing e with
  | done =>
    rw [Nat.mul_zero,Nat.zero_add,Nat.mul_zero,Nat.zero_add]
    exact Nat.mul_le_mul_left _ (harmonic_mono _ (by omega))
  | @step J K H S T U d v q t near w filled tail ih =>
    have ed := w.lower_le lo
    have dr : d+1 ≤ r := by
      have := Nat.mul_le_mul_right (d+1) w.count
      rw [Nat.one_mul] at this
      exact this.trans w.width.2.2
    have le := Nat.mul_le_mul_left P (harmonic_mono P
      (show e-1 ≤ d-1 by omega))
    rw [Nat.mul_add]
    by_cases f : size P d ^ 2 ≤ v
    · have := full P w.pos f
      have := ih w.persists (by omega)
      omega
    · have e : size P d = P/d := by
        have := w.count
        by_contra! ne
        have u : size P d = 1 := by unfold size at *; omega
        rw [u,one_pow] at f
        omega
      have hx := ih (filled.resolve_left f) (by omega)
      rw [Nat.add_sub_cancel,← harmonic_increment P w.pos,Nat.mul_add] at hx
      rw [e]
      omega

theorem total (h : Tour A B L P J S K T q t) :
    t ≤ 12*L*logFactor r ∧ P*q ≤ 24*L*logFactor r + 3*P^2*logFactor r := by
  have w : t ≤ 12*L*logFactor r := by
    have := h.ends.2.1.free.card_le
    apply h.widths.trans
    apply (harmonic_mono (4*L) (by omega : K.card-J.card ≤ r)).trans
    simpa only [← mul_assoc,show (3:ℕ)*4=12 by decide] using harmonic_bound (4*L) r
  have a := h.prices (e := 0) (fun _ _ _ => Nat.zero_le _) (Nat.zero_le _)
  have b := Nat.mul_le_mul_left P (harmonic_bound P r)
  rw [show P*(3*P*logFactor r) = 3*P^2*logFactor r by ring] at b
  rw [show 24*L*logFactor r = 2*(12*L*logFactor r) by ring]
  exact ⟨w,by omega⟩

end Tour
end NR53.Ordinary
