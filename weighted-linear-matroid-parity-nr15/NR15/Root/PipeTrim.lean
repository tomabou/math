import NR15.Root.PipeShadow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}
open Hall
variable {U W L : Finset ℕ} {X : Columns F} {u₀ : ℕ → ℕ}
variable {v₀ v₁ : Col F}
variable (w : Tried L (V ∩ L) r A B a b c d)
include w

omit w in
theorem Flow.trim (w : Flow L r c d) (s : H ⊆ L) (y₀ : ∀ i ∈ plus r H, u i = d i) :
    Flow H r c u := by
  refine ⟨fun _ m => (y₀ _ (lift m)).trans (w.copy _ (s m)),
    fun _ m n => (y₀ _ (more m)).trans (w.blank _ (s m) n)⟩

omit w in
theorem Pulse.trim (w : Pulse L r j d) (s : H ⊆ L) (y₀ : ∀ i ∈ plus r H, u i = d i) :
    Pulse H r j u := by
  refine ⟨fun _ m => (y₀ _ (more m)).trans (w.one _ (s m)),
    fun _ m => (y₀ _ (lift m)).trans (w.blank _ (s m))⟩

theorem Tried.trim (s : H ⊆ L)
    (q : ∀ j ∈ plus r (V ∩ H), ∀ i ∈ plus r H, C j i = B j i)
    (q₀ : ∀ i ∈ plus r H, v₀ i = c i) (q₁ : ∀ i ∈ plus r H, v₁ i = d i) :
    Tried H (V ∩ H) r A C a b v₀ v₁ := by
  have y (i) (m : i ∈ V ∩ H) := mem_inter.mpr ⟨(mem_inter.mp m).1,s (mem_inter.mp m).2⟩
  refine ⟨⟨?_,fun _ m => (w.flow _ (y _ m)).trim s (q _ (more m)),
    fun _ m n => (w.wire _ (y _ m) n).trim s (q _ (lift m))⟩,
    w.left.trim s q₀,w.right.trim s q₁⟩
  have t := w.narrow s
  rwa [inter_comm H,inter_assoc,inter_eq_right.mpr s] at t

omit w in
theorem Places.cols (w : Places L (V ∩ L) r) (s : H ⊆ L) :
    plus r (V ∩ L) ∩ plus r H = plus r (V ∩ H) := by
  ext i
  rw [mem_inter]
  constructor
  · rintro ⟨m,n⟩
    rcases mem_plus.mp n with p|⟨j,p,rfl⟩
    · exact more (mem_inter.mpr ⟨(mem_inter.mp ((w.real w.sub (s p)).mp m)).1,p⟩)
    by_cases z : r j = j
    · rw [z] at m ⊢
      exact more (mem_inter.mpr ⟨(mem_inter.mp ((w.real w.sub (s p)).mp m)).1,p⟩)
    exact lift (mem_inter.mpr ⟨(mem_inter.mp (w.transit _ (s p) z)).1,p⟩)
  exact fun t => ⟨mono (inter_subset_inter (Subset.refl _) s) t,mono inter_subset_right t⟩

end NR15.Root.Pipe
