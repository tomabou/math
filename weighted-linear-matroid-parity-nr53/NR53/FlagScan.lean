import NR53.FixedLogic

/-! Every disjunction over a variable range is a scalar loop. -/
set_option autoImplicit false
namespace NR53

def flagged (n : ℕ) (f : ℕ → Bool) := scan false (fun j s => f j || s) n

theorem flagged_iff (n : ℕ) (f : ℕ → Bool) : flagged n f = true ↔ ∃ j < n, f j = true := by
  induction n with
  | zero => simp [flagged,scan]
  | succ n ih =>
    change (f n || flagged n f) = true ↔ _
    rw [Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨j,h,u⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨j,by omega,u⟩
    · rintro ⟨j,h,u⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|t
      · exact Or.inl u
      · exact Or.inr ⟨_,t,u⟩

variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem Fixed.flagged {n : X → ℕ} {f : X × ℕ → Bool}
    (hn : Fixed F n) (hf : Fixed F f) (a : I → X)
    (h : Budget T) (le : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => NR53.flagged (n (a i)) (fun j => f (a i,j))) T := by
  exact hn.payScan (.bit false) ((Fixed.left.seq hf).either Fixed.right) a h le

theorem Fixed.flags {n m : X → ℕ} {f : (X × ℕ) × ℕ → Bool}
    (hn : Fixed F n) (hm : Fixed F m) (hf : Fixed F f)
    (a : I → X) (h : Budget T)
    (le : ∀ i, (n (a i):ℝ)*((m (a i):ℝ)+1) ≤ T i) :
    Paid F a (fun i => tab false (n (a i)) (fun j =>
      NR53.flagged (m (a i)) (fun k => f ((a i,j),k)))) T := by
  let U := fun i => ((m (a i):ℝ)+1)
  have u : Budget U := by intro i; unfold U; simp
  apply Paid.tabulate (n := fun i => n (a i))
    (f := fun i j => NR53.flagged (m (a i)) (fun k => f ((a i,j),k)))
    h u 1 (by simpa using le) (hn.paid a h) ((Fixed.bit false).paid a h)
  exact Fixed.flagged (Fixed.left.seq hm) hf (fun j : Tick (fun i => n (a i)) =>
    (a j.1,j.2.val)) (fun j => u j.1) (fun _ => le_add_of_nonneg_right zero_le_one)

end NR53
