import NR15.Root.VaultDark
import NR15.Root.FieldFlag

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
open DNS.Spine Fieldwork
variable {h : I → I} {f g : Mem ℕ} {c : Mem Bool} {v : Seed F} {j₀ : ℕ}

def rowsFor (A : Grid F) (s t : Stack) (f : Mem ℕ) :=
  unfoldRows s t fun i j => if f (s.2 i) = f (t.2 j) then 0 else -A i j

def seed (D : Factors F) (t : Stack) (c : Mem Bool) (f : Mem ℕ) : Seed F :=
  let s := Spine.picked t c
  ((rowsFor (sample D (pad s) (pad t)) s t f,c),f,t)

theorem contains_mask (d : Contains e K U T s t A) (a : Pointed e T t)
    (u : U ⊆ T) (r : Yard K h T) (g : Names e h T f) :
    Contains e (Fieldwork.mask K h)ᵀ U T s t
      (fun i j => if f (s.2 i) = f (t.2 j) then 0 else -A i j) := by
  intro i p j q a₀ b k l x y
  have w := d i p j q a₀ b k l x y
  dsimp only
  rw [x,y,g _ (u p),g _ q,w,transpose_apply,Fieldwork.mask,Matrix.of_apply]
  by_cases m : h j = h i
  · rw [m,ite_eq_left rfl,ite_eq_left rfl]
  have n : e (h i) ≠ e (h j) := fun y => m (a.1 (r.hub q) (r.hub (u p)) y.symm)
  rw [ite_eq_right n,ite_eq_right m,r.form.entry j i]

theorem Visible.prepared (d : Visible D e K S) (a : Pointed e T t)
    (u : T ⊆ S) (r : Yard K h T) (g : Names e h T f) (p : Paint e χ T c)
    (k : Graded K χ Bool.not) :
    Fieldwork.Prepared K h T e χ (seed D t c f) := by
  have v := a.picked p
  have q : dark χ T ⊆ T := filter_subset ..
  have z := contains_mask (s:=Spine.picked t c) (d.contains (q.trans u) u) a q r g
  have w : Covered (Fieldwork.mask K h)ᵀ T (dark χ T) :=
    fun i hi j hj x y => dark_cover (grade_mask k) T j hj i hi y x
  refine ⟨r,k,fun i j y => Subtype.ext (a.1 i.property j.property y),?_,
    fun i => p _ i.property,?_,fun i => g _ i.property⟩
  · rw [DNS.names,image_cast,cast_full]
    exact a.2
  intro i j
  exact z.unpack v a w (transposed_alt (mask_alt r.form h)) q i.property j.property

end NR15.Root.Vault
