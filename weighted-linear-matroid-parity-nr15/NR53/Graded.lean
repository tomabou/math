import NR53.Resolution

/-! P.4.1(3). Grade by side and price simultaneously. Removing a
single grade preserves the kernel even if a pair crosses the grading. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset Classical
variable {F I C V : Type} [Field F] [Fintype I] [Fintype V]
  {A : Matrix I I F} {γ : I → C} {σ : C → C} {x : I → F}

def Graded (A : Matrix I I F) (γ : I → C) (σ : C → C) :=
  ∀ i j, A i j ≠ 0 → γ j = σ (γ i)

def slice (γ : I → C) (r : C) (x : I → F) (i : I) :=
  if γ i = r then x i else 0

theorem slice_dot (γ : I → C) (r : C) (x y : I → F) :
    slice γ r x ⬝ᵥ y = x ⬝ᵥ slice γ r y := by
  apply sum_congr rfl
  intro i _
  simp [slice,ite_mul,mul_ite]

omit [Fintype I] [Fintype V] in
theorem Graded.sub (a : Graded A γ σ) (f : V → I) :
    Graded (A.submatrix f f) (γ ∘ f) σ := fun _ _ => a _ _

omit [Fintype I] in
theorem Graded.border (a : Graded A γ σ) (e : Function.Involutive σ)
    {c : I → F} {q : C} (h : ∀ i, c i ≠ 0 → γ i = q) :
    Graded (Skew.border A c) (fun i : Option I => i.elim (σ q) γ) σ := by
  rintro (_|i) (_|j) m
  · exact False.elim (m rfl)
  · exact (h _ m).trans (e q).symm
  · exact congrArg σ (h _ (neg_ne_zero.mp m)).symm
  · exact a _ _ m

theorem Graded.slice_zero (a : Graded A γ σ) (h : A *ᵥ x = 0) (r : C) :
    A *ᵥ slice γ r x = 0 := by
  ext i
  change A i ⬝ᵥ slice γ r x = 0
  rw [← slice_dot]
  by_cases d : σ (γ i) = r
  · have m : slice γ r (A i) = A i := by
      ext j
      by_cases u : A i j = 0
      · simp [slice,u]
      · simp [slice,a i j u,d]
    rw [m]; exact congrFun h i
  · have m : slice γ r (A i) = 0 := by
      ext j
      by_cases u : A i j = 0
      · simp [slice,u]
      · simp [slice,a i j u,d]
    rw [m,zero_dotProduct]

theorem Graded.keep (a : Graded A γ σ) (b : Alt A)
    {z : I → F} {r : C} (h : Regular (Skew.border A (slice γ r z))) :
    Regular (Skew.border A z) := by
  obtain ⟨v,p,q⟩ := (border_iff b).mp h
  obtain ⟨t,u⟩ := p.gen _ (a.slice_zero p.kill r)
  apply (p.test b).mpr
  intro w
  apply q
  rw [slice_dot,u,dotProduct_smul,w,smul_zero]

theorem Graded.test (a : Graded A γ σ) (b : Alt A)
    (e : Function.Involutive σ) {c z : I → F} {q r : C} (m : ∀ i, c i ≠ 0 → γ i = q)
    (h : Test A c (slice γ r z) 0) : Test A c z 0 := by
  apply (a.border e m).keep (r := r) (b.border _)
  have v : slice (fun i : Option I => i.elim (σ q) γ) r (cons 0 z) =
      cons 0 (slice γ r z) := by
    ext (_|i)
    · by_cases p : σ q = r <;> simp [slice,p]
    · rfl
  rw [v]; exact h

end NR53.Skew
