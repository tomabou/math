import NR53.EvenRank

/-! P.8. A codimension obstruction to a nonzero answer.
There is one more independent requirement than there are equations. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
section
open Matrix Finset Module
variable {F I G : Type} [Field F] [Fintype I] [Fintype G]
  {A : Matrix I I F} {c z : I → F}

theorem dimension_block (L : (I → F) →ₗ[F] (G → F))
    (Q : (I → F) →ₗ[F] (Option G → F))
    (s : Function.Surjective Q) (u : LinearMap.ker L ≤ LinearMap.ker Q) : False := by
  have m := Submodule.finrank_mono u
  have v := Submodule.finrank_le (LinearMap.range L)
  have a := L.finrank_range_add_finrank_ker
  have b := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s,finrank_top,finrank_pi,Fintype.card_option] at b
  rw [finrank_pi F (ι := G)] at v
  omega

theorem row_surj (R : Matrix G I F)
    (w : ∀ g, ∃ i, R g i ≠ 0 ∧ ∀ l, l ≠ g → R l i = 0) :
    Function.Surjective R.mulVec := by
  classical
  choose p a b using w
  intro t
  refine ⟨∑ g, (t g/R g (p g)) • axis F (p g),?_⟩
  ext i
  rw [mulVec_sum,Finset.sum_apply,sum_eq_single i]
  · rw [mulVec_smul,Pi.smul_apply]
    change _ * (R i ⬝ᵥ axis F (p i)) = _
    rw [dot_axis,div_mul_cancel₀ _ (a i)]
  · intro j _ h
    rw [mulVec_smul,Pi.smul_apply]
    change _ * (R i ⬝ᵥ axis F (p j)) = _
    rw [dot_axis,b j i (Ne.symm h),mul_zero]
  · simp

theorem no_test (N R : Matrix G I F) (s : Function.Surjective R.mulVec)
    (cc : R *ᵥ c = 0) (zz : R *ᵥ z = 0)
    (m : ∀ y, N *ᵥ y = 0 → c ⬝ᵥ y = 0 ∧ R *ᵥ A *ᵥ y = 0) :
    ¬ Test A c z 0 := by
  intro h
  let Q : Matrix (Option G) I F := Matrix.of fun g => g.elim c (R*A)
  have q (y) : Q *ᵥ y = cons (c ⬝ᵥ y) (R *ᵥ A *ᵥ y) := by
    rw [mulVec_mulVec]
    ext (_|_) <;> rfl
  apply dimension_block N.mulVecLin Q.mulVecLin
  · intro t
    obtain ⟨a,x,rfl⟩ := split t
    obtain ⟨y,rfl⟩ := s x
    obtain ⟨u,e⟩ := Regular.surj h (cons 0 (cons a y))
    obtain ⟨d,w,rfl⟩ := split u
    obtain ⟨b,v,rfl⟩ := split w
    rw [action,action,cons_eq] at e
    have r := e.2
    have l : cons (c ⬝ᵥ v) (A *ᵥ v - b • c) =
        cons a y + d • cons 0 z := sub_eq_iff_eq_add.mp r
    have f : c ⬝ᵥ v = a + d*0 := congrFun l none
    have l' : A *ᵥ v - b • c = y + d • z := funext fun i => congrFun l (some i)
    exact ⟨v,by rw [mulVecLin_apply,q,f,mul_zero,add_zero,
      sub_eq_iff_eq_add.mp l',mulVec_add,mulVec_add,mulVec_smul,mulVec_smul,
      cc,zz,smul_zero,smul_zero,add_zero,add_zero]⟩
  · intro y p
    obtain ⟨a,b⟩ := m y p
    change Q *ᵥ y = 0
    rw [q,a,b,cons_zero]

end

/-! Coordinate inclusion (also used for a list with repeated axes).
Its transpose pulls back test rows. -/
section
open Matrix Finset
variable {F V I W : Type} [Field F] [Fintype V] [Fintype I] [Fintype W]
  [DecidableEq I] {f : V → I}

def embed (f : V → I) (x : V → F) := ∑ i, x i • axis F (f i)

theorem dot_embed (f : V → I) (r : I → F) (x : V → F) :
    r ⬝ᵥ embed f x = (r ∘ f) ⬝ᵥ x := by
  unfold embed
  rw [dotProduct_sum]
  simp only [dotProduct_smul,dot_axis,smul_eq_mul]
  rw [dotProduct_comm (r ∘ f)]
  rfl

omit [Fintype I] in
theorem embed_at (h : Function.Injective f) (x : V → F) (i : V) :
    embed f x (f i) = x i := by
  unfold embed
  rw [Finset.sum_apply,sum_eq_single i]
  · simp [axis]
  · intro j _ e
    simp [axis,h.ne (Ne.symm e)]
  · simp

omit [Fintype I] in
theorem embed_out {i : I} (u : ∀ j, i ≠ f j) (x : V → F) :
    embed f x i = 0 := by
  rw [embed,Finset.sum_apply]
  exact sum_eq_zero fun j _ => by simp [axis,u j]

omit [Fintype I] in
theorem embed_back (h : Function.Injective f) (x : I → F)
    (e : ∀ i, (∀ j, i ≠ f j) → x i = 0) :
    embed f (x ∘ f) = x := by
  ext i
  by_cases m : ∃ j, i = f j
  · obtain ⟨j,rfl⟩ := m
    exact embed_at h _ j
  · rw [embed_out (not_exists.mp m),e i (not_exists.mp m)]

theorem embed_pair (A : Matrix I I F) (f : V → I) (g : W → I)
    (x : V → F) (y : W → F) :
    embed f x ⬝ᵥ A *ᵥ embed g y = x ⬝ᵥ A.submatrix f g *ᵥ y := by
  rw [dotProduct_comm,dot_embed,dotProduct_comm]
  congr 1
  exact funext fun i => dot_embed g (A (f i)) _

omit [Fintype I] [DecidableEq I] in
theorem injective_of_regular (A : Matrix I I F)
    (h : Regular (A.submatrix f f)) : Function.Injective f := by
  classical
  intro i j e
  by_contra u
  have m : A.submatrix f f *ᵥ axis F i = A.submatrix f f *ᵥ axis F j := by
    ext k
    change _ ⬝ᵥ axis F i = _ ⬝ᵥ axis F j
    rw [dot_axis,dot_axis,submatrix_apply,submatrix_apply,e]
  have r := congrFun (h.inject m) i
  simp [axis,u] at r

end

end NR53.Skew
