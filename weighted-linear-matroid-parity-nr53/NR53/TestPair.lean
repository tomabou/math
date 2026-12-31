import NR53.Skew

/-! Add a single test coordinate. A nonzero response is exactly
regularity of the bordered alternating matrix. The response vector
is determined up to a nonzero scalar. -/
set_option autoImplicit false
namespace NR53.Skew
open Matrix Finset

section
variable {F I : Type} [Field F] [Fintype I]
  {A : Matrix I I F} {c x y : I → F}

def cons (a : F) (x : I → F) : Option I → F
  | none => a
  | some i => x i

def border (A : Matrix I I F) (c : I → F) : Matrix (Option I) (Option I) F :=
  Matrix.of fun
    | none, none => 0
    | none, some i => c i
    | some i, none => -c i
    | some i, some j => A i j

omit [Field F] [Fintype I] in
@[simp] theorem cons_head (a : F) (x : I → F) : cons a x none = a := rfl
omit [Field F] [Fintype I] in
@[simp] theorem cons_tail (a : F) (x : I → F) (i) : cons a x (some i) = x i := rfl

omit [Field F] [Fintype I] in
theorem split (z : Option I → F) : ∃ a x, cons a x = z :=
  ⟨z none,z ∘ some,by ext (_|_) <;> rfl⟩

omit [Field F] [Fintype I] in
theorem cons_eq {a b : F} : cons a x = cons b y ↔ a = b ∧ x = y := by
  exact ⟨fun e => ⟨congrFun e none,funext (fun i => congrFun e (some i))⟩,
    by rintro ⟨rfl,rfl⟩; rfl⟩
omit [Fintype I] in
theorem cons_zero : cons 0 (0 : I → F) = 0 := by ext (_|_) <;> rfl
omit [Fintype I] in
theorem cons_eq_zero {a : F} : cons a x = 0 ↔ a = 0 ∧ x = 0 := by
  rw [← cons_zero,cons_eq]
theorem dot_cons (a b : F) (x y : I → F) :
    cons a x ⬝ᵥ cons b y = a*b + x ⬝ᵥ y := by
  rw [dotProduct,Fintype.sum_option]; rfl

theorem action (A : Matrix I I F) (c x : I → F) (a : F) :
    border A c *ᵥ cons a x = cons (c ⬝ᵥ x) (A *ᵥ x - a • c) := by
  ext (_|i)
  · simp [mulVec,dotProduct,Fintype.sum_option,border]
  · simp [mulVec,dotProduct,Fintype.sum_option,border]; ring

theorem Alt.border (h : Alt A) (c : I → F) : Alt (Skew.border A c) := by
  intro z
  obtain ⟨a,x,rfl⟩ := split z
  rw [action,dot_cons,dotProduct_sub,dotProduct_smul,h x,dotProduct_comm x c,smul_eq_mul]
  ring

structure KernelLine (A : Matrix I I F) (x : I → F) : Prop where
  ne : x ≠ 0
  kill : A *ᵥ x = 0
  gen : ∀ y, A *ᵥ y = 0 → ∃ t : F, y = t • x

theorem Regular.border_kernel (h : Regular (border A c))
    (u : A *ᵥ x = 0) (e : c ⬝ᵥ x = 0) : x = 0 := by
  have b := h (cons 0 x) (by simp [action,u,e,cons_zero])
  exact (cons_eq_zero.mp b).2

theorem Regular.line (h : Regular (border A c)) (a : Alt A) :
    ∃ x, KernelLine A x ∧ c ⬝ᵥ x = 1 := by
  obtain ⟨z,e⟩ := h.surj (cons 1 0)
  obtain ⟨b,u,rfl⟩ := split z
  have t := (a.border c) (cons b u)
  rw [e,dot_cons,mul_one,dotProduct_zero,add_zero] at t
  subst b
  rw [action,cons_eq,zero_smul,sub_zero] at e
  obtain ⟨p,q⟩ := e
  refine ⟨u,⟨fun z => one_ne_zero (p.symm.trans (by rw [z,dotProduct_zero])),q,?_⟩,p⟩
  intro y v
  refine ⟨c ⬝ᵥ y,sub_eq_zero.mp (h.border_kernel ?_ ?_)⟩
  · rw [mulVec_sub,mulVec_smul,v,q,smul_zero,sub_zero]
  · rw [dotProduct_sub,dotProduct_smul,p,smul_eq_mul,mul_one,sub_self]

theorem KernelLine.test (h : KernelLine A x) (a : Alt A) :
    Regular (border A c) ↔ c ⬝ᵥ x ≠ 0 := by
  refine ⟨fun b e => h.ne (b.border_kernel h.kill e),fun b z e => ?_⟩
  obtain ⟨t,y,rfl⟩ := split z
  rw [action,cons_eq_zero,sub_eq_zero] at e
  have k := a.annihilate h.kill y
  rw [e.2,dotProduct_smul,smul_eq_mul,dotProduct_comm x c] at k
  have t0 := (mul_eq_zero.mp k).resolve_right b
  rw [t0,zero_smul] at e
  obtain ⟨s,rfl⟩ := h.gen _ e.2
  have p := e.1
  rw [dotProduct_smul,smul_eq_mul] at p
  rw [(mul_eq_zero.mp p).resolve_right b,zero_smul,t0,cons_zero]

theorem border_iff (a : Alt A) :
    Regular (border A c) ↔ ∃ x, KernelLine A x ∧ c ⬝ᵥ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨x,l,e⟩ := h.line a
    exact ⟨x,l,by rw [e]; exact one_ne_zero⟩
  · rintro ⟨x,l,e⟩; exact (l.test a).mpr e

end

/-! Two external coordinates (P.3, P.5). The two possible orderings
agree on nonvanishing. The internal scalar is carried along with the
second argument, so it can also encode the empty contribution. -/
section
variable {F I : Type} [Field F] [Fintype I]
  {A : Matrix I I F} {c d x : I → F} {q r : F}

def Test (A : Matrix I I F) (c d : I → F) (q : F) :=
  Regular (border (border A c) (cons q d))

theorem test_iff (a : Alt A) :
    Test A c d q ↔ ∃ t x, KernelLine (border A c) (cons t x) ∧ q*t + d ⬝ᵥ x ≠ 0 := by
  rw [Test,border_iff (a.border c)]
  constructor
  · rintro ⟨v,k,h⟩
    obtain ⟨t,x,rfl⟩ := split v
    exact ⟨t,x,k,by rwa [dot_cons] at h⟩
  · rintro ⟨t,x,k,h⟩
    exact ⟨_,k,by rwa [dot_cons]⟩

theorem kernel_eq {b t : F} :
    border (border A c) (cons q d) *ᵥ cons b (cons t x) = 0 ↔
      q*t + d ⬝ᵥ x = 0 ∧ c ⬝ᵥ x = b*q ∧ A *ᵥ x = t • c + b • d := by
  rw [action,cons_eq_zero,sub_eq_zero,action,dot_cons]
  have e : b • cons q d = cons (b*q) (b • d) := by ext (_|_) <;> rfl
  rw [e,cons_eq,sub_eq_iff_eq_add',add_comm (t • c)]

theorem Test.flip (h : Test A c d q) : Test A d c (-q) := by
  intro z e
  obtain ⟨b,y,rfl⟩ := split z
  obtain ⟨t,x,rfl⟩ := split y
  rw [kernel_eq] at e
  have k := h (cons t (cons b x)) (kernel_eq.mpr
    ⟨by rw [e.2.1]; ring,by simpa [mul_comm] using eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e.1),by rw [e.2.2,add_comm]⟩)
  simp only [cons_eq_zero] at k ⊢
  exact ⟨k.2.1,k.1,k.2.2⟩

theorem no_double (c : I → F) : ¬ Test A c c 0 := by
  intro t
  have a := t (cons 1 (cons (-1) 0)) (kernel_eq.mpr (by simp))
  exact one_ne_zero (cons_eq_zero.mp a).1

theorem singular_head (a : Alt A) (s : ¬Regular A) {t : F}
    (k : KernelLine (border A c) (cons t x)) : t = 0 := by
  obtain ⟨z,h,n⟩ := singular_iff.mp s
  have g := k.kill
  rw [action,cons_eq_zero,sub_eq_zero] at g
  have u := a.annihilate h x
  rw [g.2,dotProduct_smul,smul_eq_mul,dotProduct_comm z c] at u
  by_contra b
  have y := (mul_eq_zero.mp u).resolve_left b
  obtain ⟨r,l⟩ := k.gen (cons 0 z) (by simp [action,h,y,cons_zero])
  have p : 0 = r*t := congrFun l none
  have m := (mul_eq_zero.mp p.symm).resolve_right b
  rw [m,zero_smul,cons_eq_zero] at l
  exact n l.2

theorem Test.singular (v : Test A c d q) (a : Alt A) (s : ¬Regular A) (r : F) :
    Test A c d r := by
  obtain ⟨t,x,k,e⟩ := (test_iff a).mp v
  have b := singular_head a s k
  exact (test_iff a).mpr ⟨t,x,k,by simpa only [b,mul_zero] using e⟩

theorem Regular.border_line (h : Regular A) (a : Alt A) (e : A *ᵥ x = c) :
    KernelLine (border A c) (cons 1 x) := by
  subst c
  refine ⟨fun g => one_ne_zero (cons_eq_zero.mp g).1,?_,?_⟩
  · rw [action,dotProduct_comm,a x,one_smul,sub_self,cons_zero]
  · intro z k
    obtain ⟨t,y,rfl⟩ := split z
    rw [action,cons_eq_zero,sub_eq_zero] at k
    have j : y = t • x := h.inject (by rw [k.2,mulVec_smul])
    exact ⟨t,by subst y; ext (_|_) <;> simp⟩

theorem Regular.test (h : Regular A) (a : Alt A) (e : A *ᵥ x = c) :
    Test A c d q ↔ q + d ⬝ᵥ x ≠ 0 := by
  rw [Test,(h.border_line a e).test (a.border c),dot_cons,mul_one]

end

end NR53.Skew
