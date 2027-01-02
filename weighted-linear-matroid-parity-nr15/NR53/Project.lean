import NR53.Compress

/-! Pivoting a single column. The exact identity works also in
characteristic two and for repeated or zero vectors. -/
set_option autoImplicit false
namespace NR53.Pivot
open Finset
variable {F J : Type} [Field F] [Fintype J] {r n k : ℕ}

def prepend {α : Type} (x : α) (y : J → α) : Option J → α
  | none => x
  | some i => y i

theorem peel_shear (x : Fin r → F) (y : J → Fin r → F) (a : J → F)
    (h : LinearIndependent F (prepend x y)) :
    LinearIndependent F (prepend x (fun i => y i - a i • x)) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  rw [Fintype.sum_option] at hc
  simp only [prepend,smul_sub,smul_smul,sum_sub_distrib,← sum_smul] at hc
  let b := c none - ∑ i, c (some i) * a i
  have e := h (prepend b (fun i => c (some i))) (by
    rw [Fintype.sum_option]
    simp only [prepend,b,sub_smul]
    convert hc using 1
    abel)
  have z (i : J) : c (some i) = 0 := e (some i)
  rintro (_|i)
  · simpa [prepend,b,z] using e none
  · exact z i

theorem project (x : Fin r → F) (y : J → Fin r → F)
    (k : Fin r) (hx : x k ≠ 0) :
    LinearIndependent F (prepend x y) ↔
      LinearIndependent F (fun i => y i - (y i k / x k) • x) := by
  let a := fun i => y i k / x k
  let z := fun i => y i - a i • x
  have eq (i : J) : z i k = 0 := by simp [z,a,div_mul_cancel₀ _ hx]
  constructor
  · intro h
    exact (linearIndependent_option.mp (peel_shear x y a h)).1
  · intro h
    have g : LinearIndependent F (prepend x z) := by
      refine linearIndependent_option.mpr ⟨h,?_⟩
      let f : (Fin r → F) →ₗ[F] F := LinearMap.proj k
      have le : Submodule.span F (Set.range z) ≤ LinearMap.ker f :=
        Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact eq i)
      exact fun u => hx (le u)
    have e : (fun i => z i - (-a i) • x) = y := by
      funext i
      simp [z]
    exact e ▸ peel_shear x z (fun i => -a i) g

def family (r : ℕ) (X : Grid F) (j : J → ℕ) (u : J) (i : Fin r) := X i.val (j u)

def row [DecidableEq F] (r k : ℕ) (X : Grid F) :=
  Elim.find r (fun i => X i k)

def projectAt (r n k a : ℕ) (X : Grid F) : Grid F :=
  rectangle r n (fun i j => X i j - X a j / X a k * X i k)

def drop [DecidableEq F] (r n k : ℕ) (X : Grid F) :=
  projectAt r n k (row r k X) X

theorem drop_iff [DecidableEq F] (r n k : ℕ) (X : Grid F)
    (j : J → ℕ) (hj : ∀ u, j u < n) :
    LinearIndependent F (family r X (prepend k j)) ↔
      row r k X < r ∧ LinearIndependent F (family r (drop r n k X) j) := by
  let x := fun i : Fin r => X i.val k
  let y := family r X j
  have e : family r X (prepend k j) = prepend x y := by
    funext u
    cases u <;> rfl
  rw [e]
  rcases Elim.find_spec r (fun i => X i k) with ⟨a,h⟩ | ⟨a,h⟩
  · have ex : x = 0 := funext (fun i => h _ i.isLt)
    have bad : ¬ row r k X < r := by unfold row; rw [a]; exact lt_irrefl _
    exact iff_of_false (fun f => f.ne_zero none ex) (fun b => bad b.1)
  · let i : Fin r := ⟨row r k X,a⟩
    have eq : family r (drop r n k X) j =
        fun u => y u - (y u i / x i) • x := by
      funext u l
      rw [family,drop,projectAt,rectangle_in _ l.isLt (hj u)]
      rfl
    rw [eq,project x y i h]
    exact ⟨fun u => ⟨a,u⟩,And.right⟩

end NR53.Pivot
