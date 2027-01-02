import NR15.Root.Components

/-! A saturated response space is a hyperplane. An incoming
functional which annihilates this space cannot obstruct the
realization of any outgoing response. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {K : Matrix I I F}
  {A : Finset I} {P : Finset I → Prop} {c d x : I → F} {b : F}

def hyper (A : Finset I) (c x : I → F) := Schur.On A x ∧ c ⬝ᵥ x = 0

theorem supported {V : Type} [Fintype V] {f : V → I} (sub : univ.image f ⊆ A)
    (x : V → F) : Schur.On A (embed f x) := by
  intro j e
  exact embed_out (f:=f) (i:=j) (fun i m => e (m.symm ▸ sub (mem_image_of_mem _ (mem_univ i)))) x

theorem multiple (n : ∃ i ∈ A, d i ≠ 0) (k : ∀ y, hyper A c y → d ⬝ᵥ y = 0) :
    ∃ b : F, b ≠ 0 ∧ ∀ i ∈ A, d i = b * c i := by
  let f := Subtype.val (p:=(· ∈ A))
  have h (y) (m : (c ∘ f) ⬝ᵥ y = 0) : (d ∘ f) ⬝ᵥ y = 0 := by
    rw [← dot_embed]
    apply k
    refine ⟨supported ?_ _,by rwa [dot_embed]⟩
    exact image_subset_iff.mpr (fun i _ => i.property)
  obtain ⟨b,u⟩ := annihilator h
  have e (i) (hi : i ∈ A) : d i = b * c i := congrFun u ⟨i,hi⟩
  refine ⟨b,?_,e⟩
  obtain ⟨i,v,z⟩ := n
  exact (mul_ne_zero_iff.mp ((e i v) ▸ z)).1

theorem Line.scale (w : Line K c x) (p : b ≠ 0) : Line K (b • c) x := by
  refine ⟨(show KernelLine _ _ from w).ne,?_,?_⟩
  · rw [action,zero_smul,sub_zero,w.zero.2,smul_dotProduct,w.zero.1,smul_zero,cons_zero]
  intro y e
  obtain ⟨r,t,rfl⟩ := split y
  rw [action,cons_eq_zero,smul_dotProduct,smul_eq_mul,sub_eq_zero,smul_smul] at e
  obtain ⟨a,g,u⟩ := w.unique ((mul_eq_zero.mp e.1).resolve_left p) e.2
  rw [(mul_eq_zero.mp a).resolve_right p,u]
  exact ⟨g,by ext (_|_) <;> simp⟩

theorem Line.touches (w : Line K c x) : ∃ i, c i ≠ 0 := by
  by_contra! h
  have eq : c = 0 := funext h
  exact one_ne_zero (w.unique (b:=1) (y:=0) (dotProduct_zero _) (by simp [eq])).1

def Across (K : Matrix I I F) (A : Finset I) (c : I → F) (P : Finset I → Prop) :=
  ∀ z, (∃ x, hyper A c x ∧ z ⬝ᵥ x ≠ 0) →
    ∃ (V : Type) (_ : Fintype V) (f : V → I),
      univ.image f ⊆ A ∧ P (univ.image f) ∧ ¬ Regular (K.submatrix f f) ∧
      Test (K.submatrix f f) (c ∘ f) (z ∘ f) 0

theorem full (a : Alt K) (h : Across K A c P) :
    Opens K A (hyper A c) P := by
  classical
  intro z e
  obtain ⟨V,_,f,s,p,n,t⟩ := h _ e
  obtain ⟨x,l,m⟩ := of_test (Binary.restricted a f) n t
  refine ⟨embed f x,⟨supported s x,by rw [dot_embed,l.zero.1]⟩,by rwa [dot_embed],?_⟩
  intro d nd k
  obtain ⟨b,bn,u⟩ := multiple nd k
  have eq : d ∘ f = b • (c ∘ f) :=
    funext fun i => u _ (s (mem_image_of_mem _ (mem_univ i)))
  have r : Line (K.submatrix f f) (d ∘ f) x := by rw [eq]; exact l.scale bn
  refine ⟨V,‹_›,f,x,s,p,rfl,r,r.touches,?_⟩
  intro y m
  rw [eq,smul_dotProduct,smul_eq_mul] at m
  exact ⟨supported s y,by rw [dot_embed]; exact (mul_eq_zero.mp m).resolve_left bn⟩

end NR15.Root.Path
