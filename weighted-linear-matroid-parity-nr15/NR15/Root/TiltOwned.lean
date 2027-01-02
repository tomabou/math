import NR15.Root.TiltJump

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


theorem chain (a : Covers P Q) (b : Covers Q R) : Covers P R := by
  intro i h g
  let D := Q \ P ∪ R \ Q
  have u : i ∈ D := by
    by_cases w : i ∈ Q
    · exact mem_union_left _ (mem_sdiff.mpr ⟨w,g⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,w⟩)
  have n : D.Nonempty := ⟨_,u⟩
  have t := D.le_max' _ u
  rcases mem_union.mp (D.max'_mem n) with e|e
  · obtain ⟨x,y,z,k⟩ := a _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
    exact ⟨x,y,fun m => k.not_ge (D.le_max' _ (mem_union_right _ (mem_sdiff.mpr ⟨m,z⟩))),
      t.trans_lt k⟩
  obtain ⟨x,y,z,k⟩ := b _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
  exact ⟨x,by_contra fun m => k.not_ge (D.le_max' _ (mem_union_left _ (mem_sdiff.mpr ⟨y,m⟩))),
    z,t.trans_lt k⟩

/-- Passing from B to A admits a simultaneous expansion upward.
The indices in S must move strictly when present. -/
structure Owned (R V : Finset ℕ) (A B : Columns F) (a b : Col F)
    (E S : Finset ℕ) : Prop where
  valid : V ⊆ R
  some : E ⊆ V
  same : ∀ i ∉ E, B i = A i
  pick : ∀ j ∈ E, ∀ Q ⊆ R, ∀ x, read Q x (B j) ≠ 0 →
    ∃ k ∈ V, j ≤ k ∧ (j ∈ S → j < k) ∧ (j = k ∨ k ∉ E) ∧
      Twin V A a b j k ∧ Twin V B a b j k ∧ read Q x (A k) ≠ 0

theorem Twin.blend (p : Twin V A a b j k) (g : Twin V B a b j k)
    (d : ∀ i, C i = A i ∨ C i = B i) : Twin V C a b j k := by
  refine ⟨fun i t => ?_,p.first,p.second⟩
  rcases d i with u|u
  · rw [u,p.equal i t]
  rw [u,g.equal i t]

theorem Owned.drop (o : Owned R V A B a b (insert i E) S) (n : i ∉ E) :
    Owned R V A (Function.update B i (A i)) a b E S := by
  let C := Function.update B i (A i)
  refine ⟨o.valid,(subset_insert ..).trans o.some,?_,?_⟩
  · intro k g
    by_cases h : k = i
    · simp [h]
    rw [Function.update_of_ne h, o.same k (by simp [h,g])]
  intro j g Q q x p
  have t : j ≠ i := fun e => n (e ▸ g)
  rw [Function.update_of_ne t] at p
  obtain ⟨k,y,r,h,z,a',b',s⟩ := o.pick j (mem_insert_of_mem g) Q q x p
  refine ⟨k,y,r,h,z.imp_right (fun u l => u (mem_insert_of_mem l)),a',a'.blend b' ?_,s⟩
  intro l
  by_cases w : l = i
  · left; simp [w]
  exact Or.inr (Function.update_of_ne w _ _)

end NR15.Root.Tilt
