import NR15.Root.Dedicated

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

/-- The normal names include the auxiliary endpoints. A temporary name has no row. -/
structure Registry (R V X Y N : Finset ℕ) (A : Columns F) (u : ℕ → ℕ) : Prop
    extends DP.Heads N u where
  board : Scene R V X Y A
  transit : X ⊆ N
  visible : ∀ i ∈ N, Present (normal X) (A i)
  upper : ∀ i ∈ N, ∀ j ∈ X, i ≤ j → A i j = 0
  old : ∀ i ∈ N, ∃ t, Line R (cell X u i) (A (u i)) (A i) t

variable (r₀ : Registry R V X Y N A u)
include r₀

theorem Registry.line (m : i ∈ N) (p : j ∈ cell X u i) : A (u i) j = 0 := by
  obtain ⟨h,q⟩ := mem_cell.mp p
  exact r₀.upper _ (r₀.mem _ m) _ h (q ▸ r₀.low _ (r₀.transit h))

theorem Registry.cut (m : i ∈ N) :
    ∃ C : Cut V R A, C.part = cell X u i ∧ C.out = A (u i) ∧ C.Tag (A i) := by
  classical
  have t : cell X u i ⊆ V := fun _ q => r₀.board.left (mem_cell.mp q).1
  have p (j : ℕ) : ∃ y, j ∈ cell X u i → Line R (cell X u i) (A (u i)) (A j) y := by
    by_cases q : j ∈ cell X u i
    · obtain ⟨z,h⟩ := r₀.old _ (r₀.transit (mem_cell.mp q).1)
      have k := (mem_cell.mp q).2
      simp only [cell,k] at h ⊢
      exact ⟨_,fun _ => h⟩
    exact ⟨0,fun z => False.elim (q z)⟩
  choose f h using p
  exact ⟨⟨_,_,f,t,t.trans r₀.board.open_.sub,h⟩,rfl,rfl,r₀.old _ m⟩

theorem Registry.no (p : P ⊆ R) (m : i ∈ N) (n : j ∈ N) (e : u i = u j) :
    ¬Pair V A (A i) (A j) P := by
  obtain ⟨C,q,c,t⟩ := r₀.cut m
  refine t.no_pair ?_ p
  rw [Cut.Tag,q,c]
  have h := r₀.old j n
  simpa only [cell,e] using h

theorem Registry.latest (h : i ∈ N) (k : j ∈ X) (m : u i ≤ j)
    (d : A i j ≠ 0) : u j = u i := by
  by_contra e
  obtain ⟨t,v⟩ := r₀.old i h
  apply d
  rw [v _ (r₀.board.open_.sub (r₀.board.left k))
    (fun p => e (mem_cell.mp p).2),r₀.upper _ (r₀.mem _ h) _ k m,mul_zero]

theorem Registry.representative (h : i ∈ N) (k : j ∈ cell X u i) : u i ≤ j := by
  obtain ⟨l,t⟩ := mem_cell.mp k
  rw [← t]; exact r₀.low j (r₀.transit l)

end Symbol
end NR15.Root.Flag
