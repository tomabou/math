import NR15.Tier.ZfEvent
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


variable {z : Book F} {e : Entry F} {mode : Bool} {y y' : Fin n → F}

def data (n : ℕ) (u : Mem F) := fun i : Fin n => u i.val

def applyOne (mode : Bool) (e : Entry F) (u : Mem F) : Mem F :=
  if mode then store u e.1.2 (u e.1.2 - e.2 * u e.1.1)
  else store u e.1.1 (u e.1.1 + e.2 * u e.1.2)

def evolve (mode : Bool) (z : Book F) (u : Mem F) :=
  scan u fun k v => applyOne mode (z.2 k) v

def applyAll (mode : Bool) (z : Book F) (u : Mem F) :=
  evolve mode z u z.1

def Acts (mode : Bool) (A : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :=
  if mode then A *ᵥ y = x else Aᵀ *ᵥ x = y

theorem Acts.trans (f : Acts mode A x y) (g : Acts mode B y y') :
    Acts mode (A*B) x y' := by
  cases mode <;> simp only [Acts,ite_true,Bool.false_eq_true,ite_false] at *
  · rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec,f,g]
  rw [← Matrix.mulVec_mulVec,g,f]

theorem applied (mode : Bool) (u : Mem F) (p : e.1.1 < n ∧ e.1.2 < n ∧ e.1.1 ≠ e.1.2) :
    Acts mode (matrix n e) (data n u) (data n (applyOne mode e u)) := by
  obtain ⟨g,h,v⟩ := p
  let j : Fin n := ⟨e.1.1,g⟩
  let i : Fin n := ⟨e.1.2,h⟩
  have t : matrix n e = changeAt j (Pi.single i e.2) := by simp [matrix,index,g,h,j,i]
  rw [t]
  cases mode
  · change (changeAt j (Pi.single i e.2))ᵀ *ᵥ data n u = _
    rw [changeAt,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_vecMulVec,
      Matrix.add_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec]
    ext a
    by_cases b : a = j
    · subst a
      simp [data,applyOne,j,i,store_same,mul_comm]
    have c : a.val ≠ e.1.1 := fun z => b (Fin.ext z)
    simp [data,applyOne,store_other _ _ c,b,Ne.symm b]
  change changeAt j (Pi.single i e.2) *ᵥ data n (applyOne true e u) = _
  ext a
  rw [change_vector]
  by_cases b : a = i
  · subst a
    simp [data,applyOne,j,i,store_other _ _ v]
  have c : a.val ≠ e.1.2 := fun z => b (Fin.ext z)
  simp [data,applyOne,store_other _ _ c,b,Ne.symm b]

theorem applied_all (mode : Bool) (u : Mem F) (p : Valid n z) :
    Acts mode (product n z) (data n u) (data n (applyAll mode z u)) := by
  suffices ∀ k ≤ z.1, Acts mode (chain (fun j => matrix n (z.2 j)) (fun _ => True) k)
      (data n u) (data n (evolve mode z u k)) from this _ le_rfl
  intro k h
  induction k with
  | zero => cases mode <;> simp [Acts,evolve,scan]
  | succ k ih =>
    rw [taken (A:=fun _ => True) trivial]
    exact (ih (Nat.le_of_succ_le h)).trans (applied mode _ (p.range k h))

end NR15.Log
