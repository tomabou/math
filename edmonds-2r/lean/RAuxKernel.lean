import RElim
import RMatrix
import UAuxKernel

/-!
# First-order kernel search

An outer scan enumerates the column addresses. For each one an inner
scan compares individual pivot indices. A free column specifies the
required column of the complementary projection. The fallback value
also has a finite expression if no free column exists.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed.Makes
open Uniform Uniform.FractionOps

variable {E : Type} {γ : Env E} {J K : E → Type}
    [∀ w, Ix (J w)] [∀ w, Ix (K w)] [∀ w, DecidableEq (K w)]
    {A : ∀ w, Matrix (J w) (K w) Slot} {B : ∀ w, Matrix (K w) (J w) Slot}

def auxOutside {r : E → ℕ} {g : ∀ w, Fin (r w) → K w}
    (hk : Width γ K) (hr : Num γ r) (hg : Reads γ (fun w => vec idx (g w))) :
    Makes γ (fun w => outside (g w)) (fun _ => opt idx) := by
  unfold outside
  refine scan hk ?_
  intro D δ σ s j hj
  refine (every (I := fun w => Fin (r (σ w))) (hr.sub s) ?_).bind ?_
  · intro T ε τ t i hi
    have ind : Index ε (fun w => g (σ (τ w)) (i w)) := hg.vec (s.trans t) i hi
    refine Makes.pure ?_
    simpa only [decide_not] using (ind.eq (hj.sub t)).not
  · intro T ε τ t free hf
    exact Makes.pure (Bit.ite (R := fun _ => opt idx) hf
      (Reads.some (R := fun _ => idx) (hj.sub t)) Reads.none)

def auxNullColumn {j : ∀ w, K w} (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : M γ B) (hc : Index γ j) :
    Makes γ (fun w => nullColumn (A w) (B w) (j w)) (fun _ => vec wire) := by
  unfold nullColumn
  refine (mv hk hj hb (ha.col hc)).bind ?_
  intro D δ σ s v hv
  refine tab (hk.sub s) ?_
  intro T ε τ t i hi
  have eye : Wire ε (fun w => if i w = j (σ (τ w)) then 1 else 0) := by
    simpa only [decide_eq_true_eq] using
      Wire.choose (hi.eq (hc.sub (s.trans t))) Wire.one Wire.zero
  exact subGate eye (hv.vec t i hi)

def auxKernel [∀ w, DecidableEq (J w)] (hj : Width γ J) (hk : Width γ K)
    (ha : Reads γ (fun w => mat (A w))) :
    Makes γ (fun w => kernel (A w)) (fun _ => vec wire) := by
  unfold kernel
  refine (Makes.elim hj hk ha).bind ?_
  intro D δ σ s z hz
  refine (auxOutside (hk.sub s) hz.left hz.right.right.left).bind ?_
  intro T ε τ t ans h
  refine Makes.option h ?_ ?_
  · intro U η υ u he
    simp only [he]
    exact Makes.pure (Reads.vecZero η _)
  · intro U η υ u j he hidx
    simp only [he]
    have su := s.trans (t.trans u)
    exact auxNullColumn (hj.sub su) (hk.sub su) ((ha.mat hk).sub su)
      ((hz.right.right.right.mat (hj.sub s)).sub (t.trans u)) hidx

end SymbolicRank.Indexed.Makes
