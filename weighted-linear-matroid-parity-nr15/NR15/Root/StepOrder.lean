import NR15.Root.Arrange

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS
variable {X Y Z : Finset I} {W : Set (I → F)}
  {L M : List (Section I F)} {l : Section I F}

variable {n : ℕ}

theorem Space.mono (q : S ⊆ T) : Space K h S c ⊆ Space K h T c :=
  fun _ m g u => m g (fun _ t => u _ ⟨t.1.trans q,t.2⟩)

theorem Later.union (a : Later K W S) (b : Later K W T) : Later K W (S ∪ T) := by
  intro x t i m
  exact (mem_union.mp m).elim (a x t i) (b x t i)

theorem Later.shrink {V : Set (I → F)} (a : Later K W S) (m : V ⊆ W) :
    Later K V S := fun _ t => a _ (m t)

theorem subs_union (a : S ⊆ T) (b : Disjoint T X) :
    (T ∪ X) \ S = (T \ S) ∪ X := by
  ext i
  rw [mem_union,mem_sdiff,mem_sdiff,mem_union]
  have d : i ∈ X → i ∉ S := fun n p => disjoint_left.mp b (a p) n
  tauto

theorem Reached.order (s : Stars K h) (a : Reached K h T c T L U)
    (u : Disjoint T X) (d : T.card ≤ n)
    (e : Later K (Space K h T c) X)
    (w : ∀ i ∈ T, c i ≠ 0 → ∃ j ∈ X, K j i ≠ 0) :
    OrderedParts K h n (T ∪ X) L (U ∪ X) := by
  induction L generalizing T with
  | nil =>
    cases a
    exact .nil _
  | cons b L ih =>
    cases a with
    | head v m y z t =>
      have ad := v.barrier s
      have o := t.peel s (Subset.refl _) ad y z rfl
      have k : Exit K b.axes ((T \ b.axes) ∪ X) := by
        rcases exit_or_start s v y with ⟨i,p,q⟩|⟨i,h,g⟩
        · exact ⟨i,mem_union_left _ p,q⟩
        obtain ⟨j,u,k⟩ := w _ (m h) g
        exact ⟨j,mem_union_right _ u,i,h,k⟩
      refine .cons v (m.trans subset_union_left) ?_ ?_ ?_ ?_
      · cases b with
        | first => exact .inl ((card_le_card m).trans d)
        | second => exact trivial
      · rw [subs_union m u]
        cases b with
        | first => exact .inl k
        | second => exact trivial
      · rw [subs_union m u]; exact z.union (e.shrink y)
      rw [subs_union m u]
      exact ih o (u.mono_left sdiff_subset) ((card_le_card sdiff_subset).trans d)
        (e.shrink (Space.mono sdiff_subset)) (fun _ r => w _ (mem_sdiff.mp r).1)

theorem Reached.cross (s : Stars K h) (a : Reached K h T c T L U)
    (z : Cross K T X c d) (p : T.card ≤ n) (v : ∃ j ∈ X, d j ≠ 0) :
    OrderedParts K h n (T ∪ X) L (U ∪ X) := by
  apply a.order s z.apart p
  · intro x m i y
    change (K *ᵥ x) i = 0
    rw [z.lr y (Space.on s m),Space.orth s m,mul_zero]
  obtain ⟨j,m,r⟩ := v
  exact fun i t q => ⟨j,m,by rw [z.entry _ m _ t]; exact mul_ne_zero r q⟩

theorem OrderedParts.pad (a : OrderedParts K h n T L U)
    (u : Disjoint T X) (d : Sealed K T X) (s : Stars K h) :
    OrderedParts K h n (T ∪ X) L (U ∪ X) := by
  induction a with
  | nil => exact .nil _
  | @cons b T S L v p f j k r ih =>
    refine .cons v (p.trans subset_union_left) f ?_ ?_ ?_
    · rw [subs_union p u]
      cases b with
      | second => exact trivial
      | first =>
        rcases j with ⟨i,m,q⟩|e
        · exact .inl ⟨i,mem_union_left _ m,q⟩
        exact .inr e
    · rw [subs_union p u]
      exact k.union fun _ m i y => d.dot i y (((v.barrier s).axis _ m).mono p)
    rw [subs_union p u]
    exact ih (u.mono_left sdiff_subset) (fun i t j m => d i t j (mem_sdiff.mp m).1)

end NR15.Root.Flag
