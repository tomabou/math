import NR15.Tier.WireSystem

/-! Matrix-free statement of elimination. The observable port
values of a closed word are unchanged, before any price filtration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset

variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ} {A B : Matrix I I F} {root : I → I} {u : I → I → F}
  {Z : FieldBook F I E V} {P : I → V} {R S : I → V → F}

structure Solution (Z : FieldBook F I E V) (S : I → V → F) : Prop where
  basis : ∀ i, S i ∘ Z.names.first = axis F i
  clean : ∀ i, Clean Z (S i)

def kernel (Z : FieldBook F I E V) (S : I → V → F) : Matrix I I F :=
  Matrix.of fun i k => S i ⬝ᵥ Z.mat *ᵥ S k

def view (P : I → V) (S : I → V → F) := fun i => S i ∘ P

structure Lifted (Z : FieldBook F I E V) (root : I → I) (A : Matrix I I F) (u : I → I → F)
    (P : I → V) (R : I → V → F) : Prop where
  clean : ∀ i, Clean Z (R i)
  port : ∀ i, R i ∘ P = u i
  form : ∀ i k, A i k = R i ⬝ᵥ Z.mat *ᵥ R k
  fixed : ∀ l : List I, Board.Saturated root {i | i ∈ l} →
    Wedge.push (extend (fun i => R i ∘ Z.names.first)) (term F l) = term F l

theorem kernel_alt (a : Alt Z.mat) (S : I → V → F) : Alt (kernel Z S) :=
  (matrixForm a).table_alt S

theorem extend_proj {Y : Type} (S : I → V → F) (l : Y → V) (x : I → F) :
    extend (fun i => S i ∘ l) x = extend S x ∘ l := by
  funext i
  simp [extend,Finset.sum_apply]

variable (s : Solution Z S) (b : Simple Z) (w : Lifted Z root A u P R) (d : Fin h ≃ E)

include s in
theorem Solution.ordinary (x : I → F) :
    extend S x ∘ Z.names.first = x := by
  rw [← extend_proj,funext s.basis]
  funext i
  exact embed_at Function.injective_id x i

include s in
theorem Solution.feasible (x : I → F) : Clean Z (extend S x) := by
  constructor
  · intro e
    change (∑ i, x i • S i) _ = _
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    rw [Pi.smul_apply,(s.clean i).1 e,smul_zero]
  intro e
  change (Z.mat *ᵥ (∑ i, x i • S i)) _ = _
  rw [mulVec_sum,Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  rw [mulVec_smul,Pi.smul_apply,(s.clean i).2 e,smul_zero]

def primary (Z : FieldBook F I E V) (R : I → V → F) (i : I) := R i ∘ Z.names.first

include s b w d

theorem Lifted.restore (i : I) : R i = extend S (primary Z R i) :=
  unique d b (w.clean i) (s.feasible _) (s.ordinary _).symm

theorem Lifted.read (i : I) : u i = extend (view P S) (primary Z R i) := by
  rw [← w.port,w.restore s b d i]
  exact (extend_proj S P _).symm

theorem Lifted.pull (a : Alt A) :
    (matrixForm (kernel_alt b.alt S)).pull (extend (primary Z R)) = matrixForm a := by
  have e : (matrixForm (kernel_alt b.alt S)).table (primary Z R) = A := by
    ext i k
    rw [w.form,w.restore s b d i,w.restore s b d k]
    exact ((matrixForm b.alt).row S _ _).symm
  apply Form.val_inj
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  rw [Form.row,e]
  rfl

theorem Lifted.evaluation (a : Alt A) (l : List I) (t : Board.Saturated root {i | i ∈ l}) :
    Wedge.push (extend (view P S)) ((matrixForm (kernel_alt b.alt S)).C (term F l)) =
      Wedge.push (extend u) ((matrixForm a).C (term F l)) := by
  have t₁ : Wedge.push (extend (primary Z R)) (term F l) = term F l := w.fixed l t
  rw [← t₁,Form.natural,w.pull s b d a,compose (w.read s b d),t₁]

end NR15.Tier.Wire
