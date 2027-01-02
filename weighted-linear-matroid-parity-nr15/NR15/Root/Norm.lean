import NR15.Root.LowCost

/-! Dynamic interval comparison. The norm of a column on an interval
is its first nonzero entry, or zero. Norms compose by a constant-time
left-biased operation and commute with nonzero field scaling.
A proportionality certificate survives arbitrary row deletions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {x y z : F} {i j k : ℕ}
  {a b : Mem F}

def EqOn (A : Grid F) (V : Finset ℕ) (i j : ℕ) (x : F) :=
  ∀ y ∈ V, A j y = x * A i y

def Proportional (A : Grid F) (V : Finset ℕ) (i j : ℕ) :=
  ∃ x, x ≠ 0 ∧ EqOn A V i j x

theorem Proportional.refl (A : Grid F) (V : Finset ℕ) (i : ℕ) :
    Proportional A V i i := ⟨1,one_ne_zero,fun _ _ => (one_mul _).symm⟩

theorem Proportional.symm (h : Proportional A V i j) : Proportional A V j i := by
  obtain ⟨x,m,d⟩ := h
  exact ⟨x⁻¹,inv_ne_zero m,fun y a => by rw [d _ a,inv_mul_cancel_left₀ m]⟩

theorem Proportional.trans (h : Proportional A V i j) (b : Proportional A V j k) :
    Proportional A V i k := by
  obtain ⟨x,m,d⟩ := h
  obtain ⟨w,p,e⟩ := b
  exact ⟨w*x,mul_ne_zero p m,fun y a => by rw [e _ a,d _ a,mul_assoc]⟩

theorem Proportional.restrict (h : Proportional A V i j) (m : W ⊆ V) : Proportional A W i j := by
  obtain ⟨x,d,g⟩ := h
  exact ⟨x,d,fun _ u => g _ (m u)⟩

def Norm (A : Grid F) (U V : Finset ℕ) (a : Mem F) :=
  (∀ i ∈ U, a i = 0 ↔ ∀ y ∈ V, A i y = 0) ∧
  (∀ i ∈ U, ∀ j ∈ U, ∀ x : F, x ≠ 0 → EqOn A V i j x → a j = x * a i)

theorem Norm.test (h : Norm A U V a) (m : i ∈ U) (n : j ∈ U) (u : x ≠ 0)
    (z : Proportional A V i j) : EqOn A V i j x ↔ a j = x * a i := by
  refine ⟨h.2 i m j n x u,?_⟩
  intro f
  by_cases d : a i = 0
  · have g : a j = 0 := by rw [f,d,mul_zero]
    exact fun y v => by rw [(h.1 j n).mp g _ v,(h.1 i m).mp d _ v,mul_zero]
  obtain ⟨q,p,q₁⟩ := z
  exact (mul_right_cancel₀ d ((h.2 i m j n q p q₁).symm.trans f)) ▸ q₁

def first (x y : F) : F := if x = 0 then y else x

@[simp] theorem first_zero : first x y = 0 ↔ x = 0 ∧ y = 0 := by
  unfold first; split <;> simp_all

theorem first_smul (u : x ≠ 0) (y z : F) : first (x*y) (x*z) = x * first y z := by
  simp [first,u,mul_ite]

theorem norm_empty (A : Grid F) (U : Finset ℕ) :
    Norm A U ∅ (fun _ => 0) := by simp [Norm]

theorem norm_one (A : Grid F) (U : Finset ℕ) (y : ℕ) :
    Norm A U {y} (fun i => A i y) := by simp [Norm,EqOn]

theorem Norm.join (h : Norm A U V a) (p : Norm A U W b) :
    Norm A U (V ∪ W) (fun i => first (a i) (b i)) := by
  constructor
  · intro i m
    simp [h.1 _ m,p.1 _ m]
    grind
  intro i m j n x u e
  dsimp
  rw [h.2 _ m _ n _ u (fun y g => e _ (mem_union_left _ g)),
    p.2 _ m _ n _ u (fun y g => e _ (mem_union_right _ g)),first_smul u]

end NR15.Root.DNS.RangeCheck
