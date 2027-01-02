import NR15.Flag.DebtUniform
/-! Only the sum of the probe widths, not the number of calls,
is charged against the intersection count. Per-position tolls
are used once on a disjoint family of subintervals. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C D a b i j k l m n o p r s t u v w : ℕ}
    {X : Rule} {q f g : Mem ℕ}

structure Tariff (X : Rule) (A B o n : ℕ) where
  count : ℕ
  toll : Mem ℕ
  due : count*A + B*use o n toll ≤ value X A B o n
  rate : Dominates X o n count toll

def invoice (X : Rule) (A B o n : ℕ) : Tariff X A B o n :=
  let z := (optimal X A B o n).uniform
  ⟨z.choose,z.choose_spec.choose,z.choose_spec.choose_spec.1,z.choose_spec.choose_spec.2⟩

theorem use_mono (h : o ≤ i) (u : i+j ≤ o+n) : use i j q ≤ use o n q := by
  have e := concatenated o (i-o) (o+n-i) q
  have f := concatenated i j (o+n-i-j) q
  rw [show i-o+(o+n-i)=n by omega,show o+(i-o)=i by omega] at e
  rw [show j+(o+n-i-j)=o+n-i by omega] at f
  omega

variable {ι : Type*} {S : Finset ι} {o₀ n₀ a₀ b₀ : ι → ℕ}

theorem use_disjoint (h : ∀ i ∈ S, o ≤ o₀ i ∧ o₀ i + n₀ i ≤ o+n)
    (u : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → o₀ i+n₀ i ≤ o₀ j ∨ o₀ j+n₀ j ≤ o₀ i) :
    ∑ i ∈ S, use (o₀ i) (n₀ i) q ≤ use o n q := by
  let b := S.sigma fun i => range (n₀ i)
  let a := fun t : Σ _ : ι, ℕ => o₀ t.1+t.2-o
  have e : Set.InjOn a b := by
    rintro ⟨i,k⟩ y ⟨j,l⟩ z g
    obtain ⟨p,r⟩ := mem_sigma.mp y
    obtain ⟨s,t⟩ := mem_sigma.mp z
    have c : k < n₀ i := mem_range.mp r
    have d : l < n₀ j := mem_range.mp t
    have w := h i p
    have v := h j s
    dsimp only [a] at g
    by_cases f : i = j
    · subst j; rw [show k=l by omega]
    have := u i p j s f
    omega
  have k : b.image a ⊆ range n := by
    intro i l
    obtain ⟨⟨j,p⟩,v,rfl⟩ := mem_image.mp l
    obtain ⟨y,z⟩ := mem_sigma.mp v
    have := h j y
    have : p < n₀ j := mem_range.mp z
    apply mem_range.mpr
    dsimp only [a]
    omega
  apply le_trans _ (sum_le_sum_of_subset (f:=fun j => q (o+j)) k)
  rw [sum_image e]
  unfold b
  rw [sum_sigma]
  refine le_of_eq (sum_congr rfl ?_)
  intro i l
  refine sum_congr rfl ?_
  intro j _
  dsimp only [a]
  rw [Nat.add_sub_of_le ((h i l).1.trans (Nat.le_add_right _ _))]

end NR15.Flag.Debt

