import NR15.Chart.Table

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open NR53.Phys NR53.Phys.Table
variable {I : Type} [Fintype I] {Z : Table F p h I}
  {g : ↥J × Bool ≃ Fin r} {w : Fin p → ℤ} {G : Trail I} {H : Form F p}
  {z : I → F} {x y : Axis p → F}

theorem sum_real (t : Z.Interior G A J w)
    (zi : ∀ i, z (Z.names.first i) = x i) :
    ∑ k, z k • Z.vector g k =
    (∑ i, x i • Z.vector g (Z.names.first i)) +
      ∑ e, z (Z.names.extra e true) • (Z.matrix g).col (Fin.natAdd p e,false) := by
  rw [← Z.names.sum_comp (fun k => z k • Z.vector g k),Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply sum_congr rfl
    intro i _
    exact congrArg (fun a => a • Z.vector g (Z.names.first i)) (zi i)
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool,forced_col]
  change _ + _ • Z.vector g (Z.names.extra e false) = _
  rw [black_zero t _ (t.row e),smul_zero,add_zero]
  rfl

theorem sum_action (Z : Table F p h I) (i : Fin (r+h+h)) (z : I → F) :
    (∑ k, z k • Z.vector g k) i =
      if i.val < r+h then (Z.mat *ᵥ z) (Z.atRow g i) else 0 := by
  rw [Finset.sum_apply]
  simp only [Table.vector,Pi.smul_apply,smul_eq_mul]
  split
  next _ =>
    exact dotProduct_comm _ _
  next _ => simp

theorem sum_target (zo : ∀ i, (Z.mat *ᵥ z) (Z.names.first i) = y i)
    (zq : ∀ e b, (Z.mat *ᵥ z) (Z.names.extra e b) = 0) :
    ∑ k, z k • Z.vector g k = target g h y := by
  funext i
  rw [sum_action]
  obtain ⟨i,rfl⟩ := (arrange g h).surjective i
  rw [row_at,target,Equiv.symm_apply_apply]
  rcases i with ⟨j,b⟩|⟨e,b⟩
  · rw [ite_eq_left (at_front _ _ _)]
    exact zo _
  split
  · exact zq e b
  rfl

theorem from_book (t : Z.Interior G A J w) (u : Trace.PortGraph Z.names Z.mat H)
    (g : ↥J × Bool ≃ Fin r) : Quotient (Z.matrix g) J H := by
  intro x
  obtain ⟨z,zi,zo,zq⟩ := u x
  rw [formula t,← sum_target zo zq,sum_real t zi,add_sub_cancel_left]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (mem_aux _ e false)

end NR15.Chart
