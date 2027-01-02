import NR15.Flag.FlatLocate
import NR15.Root.Map

/-! A semantic description of each variable-sized input. -/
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
    {x : X} {i j k p q n : ℕ}


variable [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
    {f : I → ℕ} {l : ∀ i, D i → ℕ} {g : (Σ i, D i) → ℕ} {r : (Σ i, D i) → Y}

structure Domain (x : X) (c : X → Ids) (d : X × ℕ → ℕ) (f : I → ℕ)
    (l : ∀ i, D i → ℕ) : Prop where
  list : Stack.Lists (c x) (names f)
  inject : Function.Injective f
  size : ∀ i, d (x,f i) = Fintype.card (D i)
  inside : ∀ i b, l i b < d (x,f i)
  covers : ∀ i j, j < d (x,f i) → ∃ b, l i b = j

structure Describes (x : X) (c : X → Ids) (d : X × ℕ → ℕ)
    (e : (X × ℕ) × ℕ → ℕ) (v : (X × ℕ) × ℕ → Y)
    (f : I → ℕ) (l : ∀ i, D i → ℕ) (g : (Σ i, D i) → ℕ) (r : (Σ i, D i) → Y) :
    Prop extends Domain x c d f l where
  unique : Function.Injective g
  addr : ∀ i, e ((x,f i.1),l i.1 i.2) = g i
  info : ∀ i, v ((x,f i.1),l i.1 i.2) = r i

namespace Domain
variable (h : Domain x c d f l)
include h

theorem length : (∑ k ∈ range (c x).1, d (key c x k)) = Fintype.card (Σ i, D i) := by
  rw [Fintype.card_sigma]
  exact (h.list.sum_names h.inject (fun j => d (x,j))).trans
    (sum_congr rfl fun i _ => h.size i)

theorem total : (∑ k ∈ range (c x).1, (d (key c x k)+1)) =
    Fintype.card (Σ i, D i) + Fintype.card I := by
  rw [sum_add_distrib,h.length]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  rw [h.list.2,names,card_image_of_injective _ h.inject,card_univ]

theorem locate (m : k < (c x).1) (u : j < d (key c x k)) :
    ∃ i : Σ i, D i, (key c x k,j) = ((x,f i.1),l i.1 i.2) := by
  obtain ⟨a,_,w⟩ := mem_image.mp (h.list.get m)
  unfold key at u ⊢
  rw [← w] at u ⊢
  obtain ⟨b,rfl⟩ := h.covers _ _ u
  exact ⟨⟨a,b⟩,rfl⟩

end Domain
end NR15.Flag.Numerical.Flatten

