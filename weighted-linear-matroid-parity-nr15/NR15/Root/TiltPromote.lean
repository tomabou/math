import NR15.Root.TiltOwned

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


theorem Owned.one (o : Owned R V A B a b (insert j E) S) (h : P ⊆ R)
    (t : Pair V B a b P) :
    ∃ Q ⊆ R, Pair V (Function.update B j (A j)) a b Q ∧ Covers Q P ∧
      (Q = P → j ∈ P → j ∉ S) := by
  let C := Function.update B j (A j)
  by_cases p : j ∈ P
  · obtain ⟨x,d⟩ := needle t (mem_inter.mpr ⟨p,o.some (mem_insert_self ..)⟩)
    obtain ⟨k,w,l,s,n,g,u,y⟩ := o.pick j (mem_insert_self ..) _ h x
      (d.value.trans_ne one_ne_zero)
    have v : C k = A k := by
      rcases n with rfl|n
      · exact Function.update_self ..
      have m : k ≠ j := fun e => n (mem_insert.mpr (Or.inl e))
      exact (Function.update_of_ne m _ _).trans (o.same k n)
    have z : Twin V C a b j k := by
      apply g.blend u
      intro i
      by_cases e : i = j
      · left; simp [C,e]
      exact Or.inr (Function.update_of_ne e _ _)
    have r := d.jump t w u z (fun _ _ ne => Function.update_of_ne ne _ _) (by rwa [v])
    refine ⟨jump P j k,insert_subset (o.valid w) ((erase_subset ..).trans h),r,
      jump_later (fun e => (mem_erase.mp e).1 (u.unique t p (mem_erase.mp e).2).symm) l,?_⟩
    intro e _ m
    exact (s m).ne (u.unique t p (e ▸ (show k ∈ jump P j k from mem_insert_self ..)))
  refine ⟨P,h,?_,.refl _,fun _ q => False.elim (p q)⟩
  exact Relay.change h (fun _ _ => Iff.rfl) (fun _ x _ _ => congrFun
    (Function.update_of_ne (show _ ≠ j from fun e => p (e ▸ (mem_inter.mp x).1)) _ _).symm _)
    (fun _ _ => rfl) (fun _ _ => rfl) t

theorem Owned.up (o : Owned R V A B a b E S) (h : P ⊆ R) (t : Pair V B a b P) :
    ∃ Q ⊆ R, Pair V A a b Q ∧ Covers Q P ∧ (Q = P → ∀ j ∈ P, j ∈ E → j ∉ S) := by
  induction E using Finset.induction_on generalizing P B with
  | empty =>
    obtain rfl : B = A := funext fun i => o.same i (notMem_empty _)
    exact ⟨P,h,t,.refl _,fun _ _ _ m => False.elim (notMem_empty _ m)⟩
  | @insert i E n ih =>
    obtain ⟨Q,q,u,g,m⟩ := o.one h t
    obtain ⟨T,d,f,k,j⟩ := ih (o.drop n) q u
    refine ⟨T,d,f,chain k g,?_⟩
    intro z l p w
    subst T
    obtain rfl := g.anti k
    rcases mem_insert.mp w with rfl|w
    · exact m rfl p
    exact j rfl _ p w

end NR15.Root.Tilt
