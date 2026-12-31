import NR53.Compress
import NR53.FastElimination

/-! W.1, cost of capping the row count. For r larger than n one call
to the elimination algorithm on the transpose suffices. -/
set_option autoImplicit false
namespace NR53
open Elim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

theorem wide_swap {n r : ℕ} (hn : 0 < n) (h : n ≤ r) (hs : 2 ≤ s) :
    wideTime s n r ≤ wideTime s r n := by
  have eq (k : ℕ) (hk : 0 < k) :
      (k : ℝ)^(s-1) = (k:ℝ)^(s-2)*k := by
    rw [show s-1 = s-2+1 by ring,Real.rpow_add_one (by positivity : (k:ℝ) ≠ 0)]
  unfold wideTime
  rw [eq n hn,eq r (hn.trans_le h),mul_right_comm _ (r:ℝ)]
  have le := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n)
    (Nat.cast_le.mpr h) (by linarith : 0 ≤ s-2)
  gcongr

abbrev Raw (F : Type) := (ℕ × ℕ) × Grid F

theorem paid_short (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (r n : I → ℕ) (X : I → Grid F) (hn : ∀ i, 0 < n i) (ht : ∀ i, n i ≤ r i) :
    Paid F (fun i => ((r i,n i),X i)) (fun i => short (r i) (n i) (X i))
      (fun i => wideTime s (n i) (r i)) := by
  let a := fun i => ((r i,n i),X i)
  let T := fun i => wideTime s (n i) (r i)
  have h := wide_budget hn ht hs.le
  have u := Fixed.var (F := F) (X := Raw F)
  have v := Fixed.var (F := F) (X := (Raw F × ℕ) × ℕ)
  have tr := Fixed.payRect u.fst.snd u.fst.fst
    ((v.fst.fst.snd.get v.snd).get v.fst.snd) a h
    (fun i => wide_box (hn i) (ht i) hs.le)
  have src := Paid.input (F := F) (a := a) (T := T)
  have arg := (src.fst.snd.pair (src.fst.fst.pair src.fst.fst)).pair tr
  have sol := arg.seq (paid_eliminate P hs n r r (fun i => flipTable (r i) (n i) (X i))
    hn (fun _ => le_rfl) ht)
  have z := Fixed.var (F := F) (X := Raw F × Mem ℕ)
  have y := Fixed.var (F := F) (X := ((Raw F × Mem ℕ) × ℕ) × ℕ)
  have x := y.fst.fst
  have k := x.snd.get y.fst.snd
  have l := Fixed.by_test (k.lt x.fst.fst.fst) k (.num 0)
  have dim := z.fst.fst.snd
  exact (src.pair sol.fst).seq (Fixed.payRect dim dim
    ((x.fst.snd.get l).get y.snd) _ h (fun i => wide_small (hn i) (ht i) hs.le))

theorem paid_compress (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (r n : I → ℕ) (X : I → Grid F) (hr : ∀ i, 0 < r i) (hn : ∀ i, 0 < n i) :
    Paid F (fun i => ((r i,n i),X i)) (fun i => compress (r i) (n i) (X i))
      (fun i => wideTime s (r i) (n i)) := by
  let a := fun i => ((r i,n i),X i)
  let T := fun i => wideTime s (r i) (n i)
  have h : Budget T := ((Budget.of_nat hr).mul (Budget.of_nat hn)).grow
    (fun i => wide_cover (hr i) hs.le)
  have u := Fixed.var (F := F) (X := Raw F)
  have test := (u.fst.snd.lt u.fst.fst).paid a h
  apply Paid.congr (b := fun i => if decide (n i < r i) then short (r i) (n i) (X i) else X i)
  · apply Paid.choose h test
    · let J := {i // decide (n i < r i) = true}
      have sub (j : J) : n j.val ≤ r j.val := Nat.le_of_lt (of_decide_eq_true j.property)
      exact (paid_short P hs (fun j : J => r j) (fun j => n j) (fun j => X j)
        (fun j => hn j) sub).mono (fun j => wide_swap (hn _) (sub j) hs.le)
    · exact Paid.input.snd
  · intro i; simp [compress]

end NR53
