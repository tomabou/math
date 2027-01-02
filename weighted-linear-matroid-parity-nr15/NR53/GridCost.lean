import NR53.Budget

/-! The rectangular array rule for entries of any type, including
cut membership bits. Every stored entry is individually computed. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {F X Y : Type} [Field F] [DecidableEq F] {T : I → ℝ}

def grid (b : Y) (n m : ℕ) (f : ℕ → ℕ → Y) :=
  tab (fun _ => b) n (fun i => tab b m (f i))

theorem Fixed.grid {n m : X → ℕ} {b : X → Y} {f : (X × ℕ) × ℕ → Y}
    (hn : Fixed F n) (hm : Fixed F m) (hb : Fixed F b) (hf : Fixed F f)
    (a : I → X) (ht : Budget T) (le : ∀ i,
      (n (a i) : ℝ) ≤ T i ∧ (m (a i) : ℝ) ≤ T i ∧ (n (a i) : ℝ) * m (a i) ≤ T i) :
    Paid F a (fun i => NR53.grid (b (a i)) (n (a i)) (m (a i))
      (fun j k => f ((a i,j),k))) T := by
  let U := fun i => (m (a i) : ℝ)+1
  have hu : Budget U := by intro i; unfold U; simp
  apply Paid.tabulate (n := fun i => n (a i))
    (f := fun i j => tab (b (a i)) (m (a i)) (fun k => f ((a i,j),k)))
    ht hu 2 _ (hn.paid a ht) (hb.empty.paid a ht)
  · exact Fixed.payTab (Fixed.left.seq hm) (Fixed.left.seq hb) hf
      (fun j : Tick (fun i => n (a i)) => (a j.1,j.2.val)) (fun j => hu j.1)
      (fun _ => le_add_of_nonneg_right zero_le_one)
  · intro i
    unfold U
    have h := le i
    push_cast
    linarith

end NR53
