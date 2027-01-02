import NR15.Jump.Delete

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jump

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n m i j k u v w l : ℕ} {r s K : Mem Bool} {a : Mem ℕ}

theorem Chain.cut (b : Chain K r n a) (g : Valid K r n i)
    (l : a i < n) (d : K (a i) = false) :
    Chain K (drop r (a i)) n (Jump.cut a i) := by
  have t := b.modified g l d
  constructor
  · intro j h
    have u : j ≠ a i := by intro w;rw [w,d] at h;contradiction
    exact (store_other _ _ u).trans (b.includes j h)
  · intro j q p
    by_cases e : j = i
    · subst j
      rw [Jump.cut,store_same]
      exact b.follow g l
    rw [Jump.cut,store_other _ _ e]
    have f := b.step j q (head_of p)
    have v : a j ≠ a i := by
      intro y
      have m := b.cursor g
      rw [← y] at m
      exact e (f.eq m (head_of p) (b.priority g l d))
    refine ⟨f.1,f.2.1,f.2.2.1.imp_right (fun w => (store_other _ _ v).trans w),?_⟩
    intro h u w
    simp [drop,store,f.2.2.2 h u w]
  intro j q p
  have e : j ≠ i := fun u => t.2 (u ▸ p)
  exact (store_other _ _ e).trans (b.gate j q p)

theorem Chain.advance (b : Chain K r n a) (g : Valid K r n i) (l : a i < n) :
    Valid K r n (a i+1) :=
  ⟨l,Or.inl (Or.inr (by rw [Nat.add_sub_cancel];exact (b.cursor g).2.2.1.resolve_left l.ne))⟩

theorem CacheDrop (b : Chain K r n a) (g : Valid K r n i)
    (l : a i < n) (d : K (a i) = false) :
    Valid K (drop r (a i)) n i ∧ a i < cut a i i :=
  ⟨⟨g.1,Or.inl (b.modified g l d).1⟩, (b.after g l).1.trans_eq (store_same ..).symm⟩


end NR15.Jump
