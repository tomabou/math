import NR53.RowOps
import NR53.Budget

/-! Counting the pivots and recovering a row from a pivot column.
Two linear scans, including the writes to the inverse index. -/
set_option autoImplicit false
namespace NR53.Elim
open Finset
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {n w : ℕ} {A : Table F}

def tally (w : ℕ) (a : Mem ℕ) (n : ℕ) :=
  scan 0 (fun i k => k + if a i < w then 1 else 0) n

def back (n w : ℕ) (a : Mem ℕ) :=
  scan (fun _ => n) (fun i b => if a i < w then store b (a i) i else b) n

omit [Field F] [DecidableEq F] in
theorem tally_eq (n w : ℕ) (A : Table F) : tally w A.1 n = (live n w A).card := by
  have e (m : ℕ) : tally w A.1 m = ∑ j ∈ range m, if A.1 j < w then 1 else 0 := by
    induction m with
    | zero => simp [tally,scan]
    | succ m ih => rw [sum_range_succ,← ih]; rfl
  rw [e,← Fin.sum_univ_eq_sum_range (fun j => if A.1 j < w then 1 else 0)]
  simp [live]

omit [DecidableEq F] in
theorem Reduced.back_hit (h : Reduced n w A) {j : ℕ} (hj : j < n) (hw : A.1 j < w) :
    back n w A.1 (A.1 j) = j := by
  let s := scan (fun _ => n) (fun i b => if A.1 i < w then store b (A.1 i) i else b)
  have f (k : ℕ) (l : j < k) (u : k ≤ n) : s k (A.1 j) = j := by
    induction k with
    | zero => omega
    | succ k ih =>
      change (if A.1 k < w then store (s k) (A.1 k) k else s k) (A.1 j) = _
      by_cases e : j = k
      · subst k
        rw [ite_eq_left hw,store_same]
      · have ne : A.1 j ≠ A.1 k := fun g => e (h.inj hj (by omega) hw g)
        split
        · rw [store_other _ _ ne]
          exact ih (by omega) (by omega)
        · exact ih (by omega) (by omega)
  exact f n hj le_rfl

theorem back_miss (n w : ℕ) (a : Mem ℕ) (j : ℕ) (h : ∀ i < n, a i ≠ j) :
    back n w a j = n := by
  let s := scan (fun _ => n) (fun i b => if a i < w then store b (a i) i else b)
  have e (k : ℕ) (u : k ≤ n) : s k j = n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (if a k < w then store (s k) (a k) k else s k) j = _
      split
      · rw [store_other _ _ (h k (by omega)).symm]
        exact ih (by omega)
      · exact ih (by omega)
  exact e n le_rfl

abbrev SlotArg := (ℕ × ℕ) × Mem ℕ

theorem paid_slots (F : Type) [Field F] [DecidableEq F] (n w : I → ℕ) (a : I → Mem ℕ)
    {T : I → ℝ} (h : Budget T) (hn : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => ((n i,w i),a i)) (fun i => (tally (w i) (a i) (n i),
      back (n i) (w i) (a i))) T := by
  let arg := fun i => ((n i,w i),a i)
  have x := Paid.input (F := F) (a := arg) (T := T)
  apply Paid.pair
  · apply Paid.loop (n := n) (s := fun i => tally (w i) (a i)) h
      (U := fun _ => 1) (fun _ => le_rfl) 1 (by simpa using hn) x.fst.fst
      ((Fixed.num 0).paid arg h)
    have z := Fixed.var (F := F) (X := (SlotArg × ℕ) × ℕ)
    have ok := (z.fst.fst.snd.get z.fst.snd).lt z.fst.fst.fst.snd
    exact (z.snd.inc (Fixed.by_test ok (.num 1) (.num 0))).paid _ (fun _ => le_rfl)
  · let b := fun i => scan (fun _ => n i)
      (fun j b => if a i j < w i then store b (a i j) j else b)
    apply Paid.loop (n := n) (s := b) h (U := fun _ => 1) (fun _ => le_rfl) 1
      (by simpa using hn) x.fst.fst (x.fst.fst.thenFixed Fixed.var.empty h)
    have z := Fixed.var (F := F) (X := (SlotArg × ℕ) × Mem ℕ)
    have v := z.fst.fst.snd.get z.fst.snd
    have f := Fixed.by_test (v.lt z.fst.fst.fst.snd) (z.snd.put v z.fst.snd) z.snd
    exact f.paid _ (fun _ => le_rfl)

end NR53.Elim
