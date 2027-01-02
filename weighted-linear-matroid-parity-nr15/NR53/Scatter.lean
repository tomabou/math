import NR53.PositiveInput
import NR53.Argmax

/-! Move a mask along an arbitrary list of labels, with union
semantics when the same original ID occurs more than once. -/
set_option autoImplicit false
namespace NR53
open Finset

def scatter (m : Mem ℕ) (a : Mem Bool) :=
  scan noneChosen (fun j b => if a j then store b (m j) true else b)

theorem scatter_spec (m : Mem ℕ) (a : Mem Bool) (n i : ℕ) :
    scatter m a n i = true ↔ ∃ j < n, a j = true ∧ m j = i := by
  induction n with
  | zero => simp [scatter,scan,noneChosen]
  | succ n ih =>
    change (if a n then store (scatter m a n) (m n) true else scatter m a n) i = true ↔ _
    rw [Nat.exists_lt_succ_right]
    by_cases e : a n = true
    · by_cases u : m n = i
      · simp [e,u]
      · rw [ite_eq_left e, store_other _ _ (Ne.symm u)]
        simp [u,ih]
    · simp [e,ih]

variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

theorem paid_scatter {T : I → ℝ} (m : I → Mem ℕ) (a : I → Mem Bool) (n : I → ℕ)
    (h : Budget T) (g : ∀ i, (n i:ℝ) ≤ T i) :
    Paid F (fun i => ((m i,a i),n i)) (fun i => scatter (m i) (a i) (n i)) T := by
  have u := Fixed.var (F := F) (X := (Mem ℕ × Mem Bool) × ℕ)
  have x := Fixed.var (F := F) (X := (((Mem ℕ × Mem Bool) × ℕ) × ℕ) × Mem Bool)
  let y := x.fst.fst.fst
  have b := (y.snd.get x.fst.snd).branch
    (x.snd.put (y.fst.get x.fst.snd) (.bit true)) x.snd
  exact u.snd.payScan (Fixed.bit false).empty b _ h g

end NR53
