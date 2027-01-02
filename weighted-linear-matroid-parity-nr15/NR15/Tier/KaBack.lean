import NR15.Tier.ZfGrid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Log
open NR53 NR53.Repair Matrix Finset NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k j l b r : ℕ} [NeZero n]
  {i s : Fin n} {v : F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ}


variable {z : Book F} {e : Entry F} {mode : Bool}

def undoOne (mode : Bool) (e : Entry F) := applyOne mode (e.1,-e.2)

theorem restore (mode : Bool) (u : Mem F) (h : e.1.1 ≠ e.1.2) :
    applyOne mode e (undoOne mode e u) = u := by
  funext k
  cases mode
  · by_cases a : k = e.1.1
    · subst k
      simp [undoOne,applyOne,store_same,store_other _ _ h.symm]
    simp [undoOne,applyOne,store_other _ _ a]
  by_cases a : k = e.1.2
  · subst k
    simp [undoOne,applyOne,store_same,store_other _ _ h]
  simp [undoOne,applyOne,store_other _ _ a]

def unwind (mode : Bool) (z : Book F) (u : Mem F) :=
  scan u fun k v => undoOne mode (z.2 (z.1-(k+1))) v

def undo (m : ℕ) (mode : Bool) (z : Book F) (x : Grid F) :=
  tab (fun _ => 0) m fun j => unwind mode z (x j) z.1

theorem Valid.unwind (p : Valid n z) (u : Mem F) (mode : Bool) :
    Acts mode (product n z) (data n (Log.unwind mode z u z.1)) (data n u) := by
  suffices ∀ k ≤ z.1, Acts mode (chain (fun j => matrix n (z.2 j)) (fun _ => True) k)
      (data n (Log.unwind mode z u z.1)) (data n (Log.unwind mode z u (z.1-k))) by
    simpa [product,Log.unwind,scan] using this _ le_rfl
  intro k t
  induction k with
  | zero => cases mode <;> simp [Acts]
  | succ k ih =>
    rw [taken (A:=fun _ => True) trivial]
    apply (ih (Nat.le_of_succ_le t)).trans
    have r : Log.unwind mode z u (z.1-k) =
        undoOne mode (z.2 k) (Log.unwind mode z u (z.1-(k+1))) := by
      rw [show z.1-k = z.1-(k+1)+1 by omega]
      change undoOne mode (z.2 (z.1 - (z.1-(k+1)+1))) _ = _
      rw [show z.1 - (z.1-(k+1)+1) = k by omega]
      rfl
    rw [r]
    have v := p.range _ t
    have h := applied mode (undoOne mode (z.2 k) (Log.unwind mode z u (z.1-(k+1)))) v
    rwa [restore _ _ v.2.2] at h

theorem Valid.undo {m : ℕ} (p : Valid n z) (u : Grid F) (mode : Bool) (d : k < m) :
    Acts mode (product n z) (data n (Log.undo m mode z u k)) (data n (u k)) := by
  rw [Log.undo,tab_in _ _ d]
  exact p.unwind _ _

end NR15.Log
