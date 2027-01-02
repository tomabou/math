import NR15.Root.BranchAims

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

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

/-- Only leaders with a low ordinary contact can be discovered:
all other new endpoints are temporary names. -/
def Below (X : Finset ℕ) (A : Columns F) (u : ℕ → ℕ) (i j n : ℕ) :=
  ∀ k ∈ X, n ≤ k → trim X u A i j k = 0 ∧ A j k = 0

def Fixes (N : Finset ℕ) (u v : ℕ → ℕ) (i j n : ℕ) :=
  ∀ k ∈ N, u k = k → n ≤ k → k ≠ i → k ≠ j → v k = k

def Follows (u v : ℕ → ℕ) := ∀ i j, u i = u j → v i = v j

theorem Follows.refl (u : ℕ → ℕ) : Follows u u := fun _ _ e => e
theorem Follows.trans (p : Follows u v) (q : Follows v w) : Follows u w :=
  fun _ _ e => q _ _ (p _ _ e)
theorem Follows.coarsens (p : Follows u v) (N : Finset ℕ) : Coarsens N u v :=
  fun _ _ _ _ => p _ _
theorem Follows.absorb (u : ℕ → ℕ) (i j : ℕ) : Follows u (Symbol.absorb u i j) :=
  fun _ _ e => by unfold Symbol.absorb; rw [e]

theorem Follows.included (p : Follows u v) :
    cell X u j ⊆ cell X v j :=
  fun _ m => mem_cell.mpr ⟨(mem_cell.mp m).1,p _ _ (mem_cell.mp m).2⟩

theorem Below.shrink (a : Below X A u i j n) (p : k ∈ X)
    (t : A j k ≠ 0 ∨ trim X u A i j k ≠ 0) : k < n := by
  by_contra! v
  exact t.elim (fun y => y (a _ p v).2) (fun y => y (a _ p v).1)

theorem lower (t : Ends (normal X) (trim X u A i j) (A j) k) (q : Follows u v)
    (b : v k = v j) (e : v (v j) = v j) (g : ∀ l ∈ X, v j ≤ l → A (v j) l = 0)
    (p : v j ≤ k) : Below X A v i (v j) k := by
  intro l d h
  refine ⟨?_,g _ d (p.trans h)⟩
  by_cases y : l ∈ cell X v (v j)
  · exact omitted y
  have z : l ∉ cell X v j := fun u => y (by simpa [cell,e] using u)
  have w : k ≠ l := fun r => z (mem_cell.mpr ⟨d,r ▸ b⟩)
  have r := (t l (mem_insert_of_mem d) (lt_of_le_of_ne h w)).1
  rw [outside (fun a => z (q.included a))] at r
  rwa [outside y]

theorem from_left (p : ∀ l ∈ X, k ≤ l → A i l = 0)
    (q : ∀ l ∈ X, k ≤ l → A j l = 0) :
    Below X A u i j k := fun _ m h =>
  ⟨by simp [trim,DP.skip,p _ m h],q _ m h⟩

end Symbol
end NR15.Root.Flag
