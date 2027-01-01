import RAuxOps
import RAuxKernel

/-!
# First-order controller for reduction to a short fraction

The equation matrix has two blocks of b+1 columns. The column address
selects the shifted denominator in the first block or the negated
shifted numerator in the second. The recovered kernel vector supplies
the two consecutive output blocks directly.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform Uniform.FractionOps AuxPoly

variable {E : Type} {γ : Env E} {b : E → ℕ} {x : ∀ w, Representation (2*b w)}

private def rowWidth (hb : Num γ b) : Width γ (fun w => Row (b w)) :=
  ((Num.lit 3).mul hb).succ

private def colWidth (hb : Num γ b) : Width γ (fun w => Col (b w)) :=
  hb.succ.add hb.succ

def auxEquations (hb : Num γ b) (hx : Reads γ (fun w => reprAux (2*b w) (x w))) :
    Makes γ (fun w => equations (x w)) (fun _ => mat) := by
  unfold equations
  refine matrix (rowWidth hb) (colWidth hb) ?_
  intro D δ σ s i j hi hj
  have row : Num δ (fun w => (i w).val) := hi
  have col : Num δ (fun w => (Ix.equiv (j w)).val) := hj
  have width := hb.succ.sub s
  have deg := (Num.lit 2).mul hb
  refine Makes.ifCases _ (col.lt width) ?_ ?_
  · intro T ε τ t test
    let k : ∀ w, Fin (b (σ (τ w)) + 1) :=
      fun w => ⟨(Ix.equiv (j (τ w))).val,of_decide_eq_true (test w)⟩
    have eq : ∀ w, j (τ w) = .inl (k w) :=
      fun _ => Ix.equiv.injective (Fin.ext rfl)
    simp only [eq]
    exact Makes.pure (Reads.coeffShift (deg.sub (s.trans t)) (hx.right.sub (s.trans t))
      (row.sub t) (col.sub t))
  · intro T ε τ t test
    have ge : ∀ w, b (σ (τ w)) + 1 ≤ (Ix.equiv (j (τ w))).val :=
      fun w => Nat.le_of_not_lt (of_decide_eq_false (test w))
    let k : ∀ w, Fin (b (σ (τ w)) + 1) := fun w =>
      ⟨(Ix.equiv (j (τ w))).val - (b (σ (τ w)) + 1),by
        have hi' : (Ix.equiv (j (τ w))).val < (b (σ (τ w))+1) + (b (σ (τ w))+1) :=
          (Ix.equiv (j (τ w))).isLt
        omega⟩
    have eq : ∀ w, j (τ w) = .inr (k w) := by
      intro w
      apply Ix.equiv.injective
      exact Fin.ext (Nat.add_sub_of_le (ge w)).symm
    simp only [eq]
    exact Makes.neg (Reads.coeffShift (deg.sub (s.trans t)) (hx.left.sub (s.trans t))
      (row.sub t) ((col.minus width).sub t))

def auxCompress (hb : Num γ b) (hx : Reads γ (fun w => reprAux (2*b w) (x w))) :
    Makes γ (fun w => compress (x w)) (fun w => reprAux (b w)) := by
  unfold compress
  refine (auxEquations hb hx).bind ?_
  intro D δ σ s a ha
  refine (auxKernel (rowWidth (hb.sub s)) (colWidth (hb.sub s)) ha).bind ?_
  intro T ε τ t v hv
  exact Makes.pure (Reads.splitAux (hb.sub (s.trans t)) hv)

end SymbolicRank.Indexed.Makes
