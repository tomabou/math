import NR15.Last.StripOk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open RangeCheck
def bound (s : Stack) (u i : ℕ) := min s.1 (i*(u+1))
def blockSet (s : Stack) (u i : ℕ) := support (s.front (bound s u i))
def splice (s : Stack) (u i : ℕ) (y : Answer) : Stack :=
  let n := y.1.1 + (bound s u (i+1) - bound s u i)
  (n,tab 0 n (fun k => if k < y.1.1 then y.1.2 k else s.2 (bound s u i + (k-y.1.1))))

variable {i : ℕ}
theorem grows (s : Stack) (u i : ℕ) :
    bound s u i ≤ bound s u (i+1) ∧ bound s u (i+1) ≤ bound s u i + (u+1) := by
  unfold bound
  rw [Nat.succ_mul]
  omega

theorem splice_size (s : Stack) (h : y.1.1 ≤ u) (i : ℕ) :
    (splice s u i y).1 ≤ 2*u+1 := by
  have := grows s u i
  simp only [splice];omega

theorem splice_old (s : Stack) (u i : ℕ) {k : ℕ} (h : k < y.1.1) :
    y.1.2 k ∈ support (splice s u i y) := by
  have l : k < (splice s u i y).1 := h.trans_le (Nat.le_add_right _ _)
  refine mem_image.mpr ⟨k,mem_range.mpr l,?_⟩
  simp only [splice] at l ⊢
  rw [tab_in _ _ l,ite_eq_left h]

theorem splice_in (old : Valid A (blockSet s u i) Q u y) :
    support (splice s u i y) ⊆ blockSet s u (i+1) := by
  intro x hx
  obtain ⟨k,v,rfl⟩ := mem_image.mp hx
  have l := mem_range.mp v
  simp only [splice] at l ⊢
  rw [tab_in _ _ l]
  split
  next hk =>
    obtain ⟨r,b,e⟩ := mem_image.mp (old.rows k hk)
    have g : r < bound s u i := mem_range.mp b
    exact mem_image.mpr ⟨r,mem_range.mpr (g.trans_le (grows s u i).1),e⟩
  next hk =>
    exact mem_image_of_mem s.2 (mem_range.mpr (show bound s u i + (k-y.1.1) <
      bound s u (i+1) from by omega))

theorem splice_fresh (s : Stack) (u i : ℕ) (y : Answer) :
    blockSet s u (i+1) ⊆ blockSet s u i ∪ support (splice s u i y) := by
  intro x hx
  obtain ⟨k,v,rfl⟩ := mem_image.mp hx
  have l : k < bound s u (i+1) := mem_range.mp v
  apply mem_union.mpr
  by_cases h : k < bound s u i
  · exact Or.inl (mem_image_of_mem s.2 (mem_range.mpr h))
  right
  let p := y.1.1+(k-bound s u i)
  have r : p < (splice s u i y).1 := by simp only [p,splice];omega
  refine mem_image.mpr ⟨p,mem_range.mpr r,?_⟩
  simp only [splice] at r ⊢
  rw [tab_in _ _ r,ite_eq_right (by unfold p;omega),
    show bound s u i + (p-y.1.1) = k by unfold p;omega]
  rfl


end NR15.Last
