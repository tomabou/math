import FastLDMI.Redo.Dispatch

/-! # Row differences of the old physical basis -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Former
open Polar Arbor Unroll Replay Response MM MM.Schur
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {k : ℕ} {P : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Path P D s} {i : Fin k} {t : ℕ}

def rho (s : Fin k → Event V K) : Matrix (Fin k) V K :=
  Matrix.of fun i => (s i).row - Star.unitVec K (s i).hub

def delta (w : Path P D s) : Matrix (Fin k) V K :=
  Matrix.of fun i => forms w i - w.L i (s i).hub

def earlier (s : Fin k → Event V K) : Sq K k :=
  Matrix.of fun i j => if j < i then rho s i (s j).hub else 0

def system (s : Fin k → Event V K) : Sq K k := 1 - earlier s

def prefixRows (s : Fin k → Event V K) (Y : Matrix (Fin k) V K) (t : ℕ) : Matrix V V K :=
  Matrix.of fun a b => ∑ j : Fin k, if j.val < t then
    if a = (s j).hub then Y j b else 0 else 0

omit [Fintype V] in
theorem prefix_step (s : Fin k → Event V K) (Y : Matrix (Fin k) V K) (i : Fin k)
    (a b : V) :
    prefixRows s Y (i.val+1) a b =
      prefixRows s Y i a b + (if a = (s i).hub then Y i b else 0) := by
  let f (j : Fin k) := if a = (s j).hub then Y j b else 0
  have e (j : Fin k) : (if j.val < i.val+1 then f j else 0) =
      (if j.val < i.val then f j else 0) + (if j = i then f i else 0) := by
    by_cases h : j = i
    · subst j; simp
    simp only [if_neg h,add_zero,show j.val < i.val+1 ↔ j.val < i.val by omega]
  change (∑ j : Fin k, if j.val < i.val+1 then f j else 0) = _ + f i
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rfl

theorem partial_sum (w : Path P D s) (h : t ≤ k) :
    w.L t = w.L 0 + prefixRows s (delta w) t := by
  induction t with
  | zero => ext; simp [prefixRows]
  | succ t ih =>
    let i : Fin k := ⟨t,h⟩
    ext a b
    have c := congrFun (congrFun (ih (Nat.le_of_succ_le h)) a) b
    rw [Matrix.add_apply] at c
    rw [Matrix.add_apply,prefix_step _ _ i,← add_assoc,← c]
    by_cases v : a = (s i).hub
    · subst a; rw [if_pos rfl]
      exact (add_sub_cancel _ _).symm
    rw [if_neg v,add_zero,(w.step i).matrix,other_row v]

theorem delta_eq (w : Path P D s) (i : Fin k) :
    delta w i = rho s i ᵥ* w.L i := by
  ext j
  change w.L (i.val+1) (s i).hub j - w.L i (s i).hub j =
    (((s i).row - Star.unitVec K (s i).hub) ᵥ* w.L i) j
  rw [(w.step i).matrix,Matrix.mul_apply,fan,updateRow_self,sub_vecMul,Pi.sub_apply]
  simp only [vecMul,Star.unit_dot]; rfl

theorem delta_support (w : Path P D s) (i : Fin k) : Supp (s i).scope (delta w i) := by
  intro j h
  change w.L (i.val+1) (s i).hub j - w.L i (s i).hub j = 0
  have v : (w.x (i.val+1)).m (s i).hub ≠ (w.x (i.val+1)).m j :=
    fun t => h (((w.step i).scope _).mpr
      (t.symm.trans (((w.step i).scope _).mp (w.step i).hub)))
  rw [(w.valid _).block.zero v,(w.valid _).block.zero (mt (w.step i).finer v),sub_zero]

end
end FastLDMI.Former
