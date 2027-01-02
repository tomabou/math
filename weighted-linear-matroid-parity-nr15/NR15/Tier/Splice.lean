import NR15.Tier.Projection
import Mathlib.Data.Fintype.BigOperators

/-!
Joining pivots and residual pivots. Only the pivot columns need be
retained, at their original values. A single linear projection sends
every column to the residual used in the next pass.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier
open Set Submodule Sum
variable {F V J P R W : Type} [Field F] [AddCommGroup V] [Module F V]
  [Preorder W] {x : J → V} {w : J → W} {p : P → J} {r : R → J}

theorem Tiers.transfer (h : Tiers F x w p) (e : range p = range r)
    (u : Function.Injective r) : Tiers F x w r := by
  have g (i : R) : ∃ j : P, p j = r i := by
    exact show r i ∈ range p from e.symm ▸ mem_range_self _
  choose f hf using g
  have inj : Function.Injective f := fun i j t =>
    u ((hf i).symm.trans ((congrArg p t).trans (hf j)))
  constructor
  · have a := h.independent.comp f inj
    simpa only [Function.comp_def,hf] using a
  · intro d
    refine le_antisymm (above_comp_le _ _ _ _ _) ?_
    rw [← h.complete]
    apply above_le
    intro i hi
    have s : p i ∈ range r := by rw [← e]; exact mem_range_self _
    obtain ⟨j,q⟩ := s
    simp only [Function.comp_apply,← q] at hi ⊢
    exact mem_above (y := j) (w := w ∘ r) F (x ∘ r) hi

theorem splice_independent [Fintype P] [Fintype R]
    (H : V →ₗ[F] V) (kill : ∀ i, H (x (p i)) = 0)
    (base : LinearIndependent F (x ∘ p))
    (res : LinearIndependent F (H ∘ x ∘ r)) :
    LinearIndependent F (x ∘ Sum.elim p r) := by
  rw [Fintype.linearIndependent_iff] at base res ⊢
  intro g e
  rw [Fintype.sum_sum_type] at e
  simp only [Function.comp_apply,Sum.elim_inl,Sum.elim_inr] at e
  have q := congrArg H e
  simp only [map_add,map_sum,map_smul,kill,smul_zero,Finset.sum_const_zero,zero_add,map_zero] at q
  have c : ∀ j, g (inr j) = 0 := res _ q
  simp only [c,zero_smul,Finset.sum_const_zero,add_zero] at e
  have a : ∀ i, g (inl i) = 0 := base _ e
  rintro (i|j)
  · exact a i
  · exact c j

theorem splice [Fintype P] [Fintype R] (H : V →ₗ[F] V)
    (kill : ∀ i, H (x (p i)) = 0) (base : LinearIndependent F (x ∘ p))
    (adjust : ∀ i, x i - H (x i) ∈ above F (x ∘ p) (w ∘ p) (w i))
    (res : Tiers F (H ∘ x) w r) :
    Tiers F x w (Sum.elim p r) := by
  refine ⟨splice_independent H kill base res.independent,?_⟩
  intro d
  refine le_antisymm (above_comp_le _ _ _ _ _) ?_
  let j := Sum.elim p r
  let A := above F (x ∘ j) (w ∘ j) d
  have adj (i) (h : d ≤ w i) : x i - H (x i) ∈ A := by
    have l : above F (x ∘ p) (w ∘ p) (w i) ≤ A :=
      above_le fun k u => mem_above (y := inl k) (w := w ∘ j) F (x ∘ j) (h.trans u)
    exact l (adjust i)
  have sub : above F (H ∘ x) w d ≤ A := by
    rw [← res.complete]
    apply above_le
    intro k hk
    have m := mem_above (y := inr k) (w := w ∘ j) F (x ∘ j) hk
    change x (r k) ∈ A at m
    simpa only [sub_sub_cancel,Function.comp_apply] using A.sub_mem m (adj (r k) hk)
  apply above_le
  intro i hi
  have z : H (x i) ∈ A := sub (mem_above F _ hi)
  simpa only [sub_add_cancel] using A.add_mem (adj i hi) z

end NR15.Tier
