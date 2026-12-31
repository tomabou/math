import NR53.Labels
import NR53.Budget

/-! A full refinement by m bits takes O((n+1)(m+1)) operations.
One temporary table indexed by the representative and one bit is used. -/
set_option autoImplicit false
namespace NR53.Refine
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ}

theorem paid_last {n : X → ℕ} {f : X × ℕ → ℕ}
    (hn : Fixed F n) (hf : Fixed F f) (a : I → X)
    (h : Budget T) (le : ∀ i, (n (a i):ℝ) ≤ T i) :
    Paid F a (fun i => last (fun j => f (a i,j)) (n (a i))) T := by
  have x := Fixed.var (F := F) (X := (X × ℕ) × Mem ℕ)
  exact hn.payScan (Fixed.num 0).empty (x.snd.put (x.fst.seq hf) x.fst.snd) a h le

theorem paid_split {n : X → ℕ} {f : X × ℕ → Bool}
    (hn : Fixed F n) (hf : Fixed F f) (a : I → X × Mem ℕ)
    (h : Budget T) (le : ∀ i, (n (a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => split (n (a i).1) (fun j => f ((a i).1,j)) (a i).2) T := by
  have x := Fixed.var (F := F) (X := (X × Mem ℕ) × ℕ)
  have bit := (x.fst.fst.pair x.snd).seq hf
  have key := ((Fixed.num 2).times (x.fst.snd.get x.snd)).inc bit.ofBool
  have l := paid_last (Fixed.left.seq hn) key a h le
  have y := Fixed.var (F := F) (X := (X × Mem ℕ) × Mem ℕ)
  have z := Fixed.var (F := F) (X := ((X × Mem ℕ) × Mem ℕ) × ℕ)
  exact (Paid.input.pair l).seq ((y.fst.fst.seq hn).payTab (.num 0)
    (z.fst.snd.get ((z.fst.fst.pair z.snd).seq key)) _ h le)

theorem paid {n m : X → ℕ} {f : (X × ℕ) × ℕ → Bool}
    (hn : Fixed F n) (hm : Fixed F m) (hf : Fixed F f) (a : I → X)
    (h : Budget T) (le : ∀ i, (m (a i):ℝ) * ((n (a i):ℝ)+1) ≤ T i) :
    Paid F a (fun i => classes (n (a i)) (fun j k => f ((a i,j),k)) (m (a i))) T := by
  let S := fun i => classes (n (a i)) (fun j k => f ((a i,j),k))
  let U := fun i => ((n (a i):ℝ)+1)
  have hu : Budget U := by intro i; unfold U; simp
  apply Paid.loop (s := S) h hu 1 (by simpa using le)
    (hm.paid a h) ((Fixed.num 0).empty.paid a h)
  exact paid_split (Fixed.left.seq hn) hf
    (fun j : Tick (fun i => m (a i)) => ((a j.1,j.2.val),S j.1 j.2.val))
    (fun j => hu _) (fun j => le_add_of_nonneg_right zero_le_one)

end NR53.Refine
