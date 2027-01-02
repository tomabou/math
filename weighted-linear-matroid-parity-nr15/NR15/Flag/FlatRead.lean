import NR15.Flag.FlatDomain

/-! The assembled stack is an enumeration without repetitions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical.Flatten
open NR53 NR15.Run NR15.Root.DNS Finset
open scoped Classical
variable {F X Y I : Type} [Field F] [DecidableEq F]
    {ι : Type} {a : ι → X} {T : ι → ℝ}
    {c : X → Ids} {d : X × ℕ → ℕ} {z : X → Y}
    {e : (X × ℕ) × ℕ → ℕ} {v : (X × ℕ) × ℕ → Y}
    {x : X} {i j p q n : ℕ}


variable [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
    {f : I → ℕ} {l : ∀ i, D i → ℕ} {g : (Σ i, D i) → ℕ} {r : (Σ i, D i) → Y}

namespace Describes
variable (h : Describes x c d e v f l g r)
include h

theorem each (i : Σ i, D i) : Placed (table c d z e v x) (g i) (r i) := by
  apply placed
  · intro k m j u p
    obtain ⟨a,w⟩ := h.locate m u
    rw [w,h.addr] at p
    rw [w,h.info,h.unique p]
  obtain ⟨k,m,t⟩ := h.list.exists (named f i.1)
  refine ⟨k,m,l i.1 i.2,?_,?_⟩
  · rw [key,t]; exact h.inside i.1 i.2
  rw [key,t]; exact h.addr i

theorem entries : Stack.Lists (table c d z e v x).1 (names g) := by
  have m : (table c d z e v x).1.1 = #(names g) := by
    rw [table,size_built,h.length,names,card_image_of_injective _ h.unique,card_univ]
  refine ⟨(eq_of_subset_of_card_le ?_ ?_).symm,m⟩
  · intro j v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact (h.each i).1
  unfold RangeCheck.support
  exact card_image_le.trans ((card_range _).le.trans m.le)

theorem lookup (i : Σ i, D i) : (table c d z e v x).2 (g i) = r i :=
  (h.each i).2

end Describes
end NR15.Flag.Numerical.Flatten

