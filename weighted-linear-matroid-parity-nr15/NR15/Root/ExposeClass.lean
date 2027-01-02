import NR15.Root.Backdrop

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

def trim (X : Finset ℕ) (u : ℕ → ℕ) (A : Columns F) (i j : ℕ) :=
  DP.skip (cell X u j) (A i)

theorem outside (h : k ∉ cell X u j) : trim X u A i j k = A i k := by simp [trim,DP.skip,h]
theorem omitted (h : k ∈ cell X u j) : trim X u A i j k = 0 := by simp [trim,DP.skip,h]

variable (t : Registry R V X Y N A u)
include t

theorem Registry.expose (m : i ∈ N) (n : j ∈ N) (l : Replay X A (u i) i Q)
    (d : Replay X A (u j) j P)
    (s : Best R (Pair V A (trim X u A (u i) (u j)) (A (u j))) U₀) :
    Best R (Pair V A (A i) (A j)) (U₀ ∪ P ∪ Q) ∧
    Disjoint U₀ P ∧ Disjoint (U₀ ∪ P) Q := by
  have b (k) (_ : k ∈ R) (a : k ∉ cell X u j) : A (u i) k = trim X u A (u i) (u j) k :=
    Eq.symm (outside (by simpa [cell,t.fixed _ n] using a))
  obtain ⟨w,p⟩ := t.add n d s.swap b
  obtain ⟨z,q⟩ := t.add m l w.swap (fun _ _ _ => rfl)
  exact ⟨z,p,q⟩

theorem Registry.trim (n : Chief N u j)
    (s : Best R (Pair V A (A i) (A j)) P) :
    Best R (Pair V A (Symbol.trim X u A i j) (A j)) P := by
  obtain ⟨C,d,_,w⟩ := t.cut n.mem
  apply Best.swap
  apply s.swap.transfer
  intro Q p
  exact ⟨fun q => w.erase q p (fun _ _ m => outside (d ▸ m)),
    fun q => w.erase q p (fun _ _ m => (outside (d ▸ m)).symm)⟩

theorem Registry.early (q : Chief N u j) (_p : k ∈ R)
    (l : k < j) : Symbol.trim X u A i j k = A i k := by
  exact outside (fun e => l.not_ge (q.fixed ▸ t.representative q.mem e))

theorem Registry.earlier (m : Chief N u i) (n : Chief N u j)
    (q : j < i) (p : k ∈ X)
    (w : Symbol.trim X u A i j k ≠ 0 ∨ A j k ≠ 0) :
    k < i ∧ u k ≠ j ∧ u k ≠ i := by
  have h : k < i := by
    by_contra! c
    apply w.elim
    · intro e; exact e (by simp [Symbol.trim,DP.skip,t.upper i m.mem k p c])
    exact fun e => e (t.upper _ n.mem _ p (q.le.trans c))
  refine ⟨h,?_,fun e => h.not_ge (e ▸ t.low _ (t.transit p))⟩
  intro e
  have a := mem_cell.mpr (show k ∈ X ∧ u k = u j from ⟨p,e.trans n.fixed.symm⟩)
  exact w.elim (fun x => x (omitted a)) (fun y => y (n.fixed ▸ t.line n.mem a))

end Symbol
end NR15.Root.Flag
