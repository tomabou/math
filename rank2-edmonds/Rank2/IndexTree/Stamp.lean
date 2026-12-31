import Rank2.IndexTree.Tree
/-! What can be deduced from the pivot and label of a range of columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local Finset
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K} [DecidableEq I]

namespace Tree
variable {t t' t₁ t₂ : Tree I} {S U : Finset I} {e : I} {x y : Fin n → K}
    {f : Fin n → Fin n} {X Y : Matrix (Fin n) I K}

def Stamp (g : Gauge K) (h : ℕ) (X : Matrix (Fin n) I K) (S : Finset I)
    (z : Node n K) :=
  Stage.Bounded g h z.1 ∧ Shape (X.submatrix id ((↑) : S → I)) z.1 z.2

variable {a c : Node n K}

omit [DecidableEq I] in
theorem Stamp.zero (ha : Stamp g h X S a) (i : Fin n) :
    a.1 i = 0 ↔ ∀ e ∈ S, X i e = 0 := by
  simpa only [Matrix.submatrix_apply,id_eq,Subtype.forall] using ha.2.zero i

omit [DecidableEq I] in
theorem Stamp.rel (ha : Stamp g h X S a) (i j : Fin n) {k : K} (hk : k ≠ 0) :
    (∀ e ∈ S, X i e = k * X j e) ↔ a.2 i = a.2 j ∧ a.1 i = k * a.1 j := by
  simpa only [Matrix.submatrix_apply,id_eq,Subtype.forall] using ha.2.rel i j k hk

omit [DecidableEq I] in
theorem Stamp.transfer (ha : Stamp g h X S a) (he : ∀ e ∈ S, ∀ i, Y i e = X i e) :
    Stamp g h Y S a := by
  refine ⟨ha.1,?_⟩
  have hh : Y.submatrix id ((↑) : S → I) = X.submatrix id ((↑) : S → I) := by
    ext i e;exact he _ e.property i
  rw [hh];exact ha.2

variable [DecidableEq K]
theorem Stamp.glue (ha : Stamp g h X S a) (hc : Stamp g h X U c)
    (hf : Glue a.1 c.1 a.2 c.2 f) (hb : Stage.Bounded g h (fun i => pick (a.1 i) (c.1 i))) :
    Stamp g h X (S ∪ U) ((fun i => pick (a.1 i) (c.1 i)),f) := by
  have hJ := joined ha.2 hc.2 hf
  have hu (p : I → Prop) : (∀ e ∈ S ∪ U, p e) ↔ (∀ e ∈ S, p e) ∧ (∀ e ∈ U, p e) := by
    simp [or_imp,forall_and]
  refine ⟨hb,⟨fun i => ?_,fun i j k hk => ?_⟩⟩
  · simpa only [Subtype.forall,Matrix.submatrix_apply,id_eq,Sum.forall,fromCols_apply_inl,
      fromCols_apply_inr,hu] using hJ.zero i
  · simpa only [Subtype.forall,Matrix.submatrix_apply,id_eq,Sum.forall,fromCols_apply_inl,
      fromCols_apply_inr,hu] using hJ.rel i j k hk

end Tree
end Rank2.Keys

