import NR53.Assemble

/-! At zero length the current internal correction is pulled back,
including all past additions to the pivot coordinate. No correction
creates a new contact of negative price. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

variable {p s : I → ℤ} {f : I → F} {j : I} {a : ℤ} {B : Form F (I → F)}

omit [Fintype I] in
theorem Legal.back (v : Legal (stretch p j a) s B) (l : 0 ≤ a) : Legal p s B := by
  intro i k e
  have d : i ≠ k := by rintro rfl; exact e (B.alt _)
  obtain ⟨m,q⟩ := v i k e
  refine ⟨?_,q⟩
  unfold stretch at m
  split_ifs at m <;> first | omega | grind

def Allowed (p s : I → ℤ) (j : I) (f : I → F) :=
  ∀ i, f i ≠ 0 → p j ≤ p i ∧ s j = s i

def offset (j : I) (f : I → F) (i : I) := f i - axis F i j

omit [Fintype I] in
theorem Allowed.coeff (u : Allowed p s j f) (i : I) (v : offset j f i ≠ 0) :
    p j ≤ p i ∧ s j = s i := by
  by_cases q : j = i
  · subst i; exact ⟨le_rfl,rfl⟩
  · exact u i (by simpa [offset,axis,q] using v)

theorem rebase_axis (j : I) (f : I → F) (i : I) :
    rebase j f (axis F i) = axis F i + offset j f i • axis F j := by
  simp [rebase,offset]

theorem rebase_entry (B : Form F (I → F)) (j : I) (f : I → F) (i k : I) :
    (B.pull (rebase j f)).val (axis F i) (axis F k) =
      B.val (axis F i) (axis F k) + offset j f i * B.val (axis F j) (axis F k) +
        offset j f k * B.val (axis F i) (axis F j) := by
  change B.val (rebase j f (axis F i)) (rebase j f (axis F k)) = _
  simp [rebase_axis,map_add,map_smul,B.alt]

theorem Legal.undo (v : Legal p s B) (u : Allowed p s j f) :
    Legal p s (B.pull (rebase j f)) := by
  intro i k e
  rw [rebase_entry] at e
  by_cases m : B.val (axis F i) (axis F k) = 0
  · rw [m,zero_add] at e
    by_cases h : offset j f i * B.val (axis F j) (axis F k) = 0
    · rw [h,zero_add] at e
      obtain ⟨q,z⟩ := u.coeff _ (left_ne_zero_of_mul e)
      obtain ⟨r,b⟩ := v _ _ (right_ne_zero_of_mul e)
      constructor <;> omega
    · obtain ⟨q,z⟩ := u.coeff _ (left_ne_zero_of_mul h)
      obtain ⟨r,b⟩ := v _ _ (right_ne_zero_of_mul h)
      constructor <;> omega
  · exact v _ _ m

omit [Fintype I] in
theorem Legal.plus {C : Form F (I → F)} (v : Legal p s B) (u : Legal p s C) :
    Legal p s (B.plus C) := by
  intro i k e
  change B.val _ _ + C.val _ _ ≠ 0 at e
  by_cases m : B.val (axis F i) (axis F k) = 0
  · rw [m,zero_add] at e; exact u _ _ e
  · exact v _ _ m

end NR53.Wedge
