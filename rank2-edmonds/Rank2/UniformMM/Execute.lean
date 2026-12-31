import Rank2.UniformMM.Tape
import Mathlib.Algebra.BigOperators.Fin

/-! A direct interpreter on finite vectors, including its agreement with Code. -/
set_option autoImplicit false
namespace Rank2.UniformMM

@[reducible] def Shape.V (K : Type) : Shape → Type
  | .num => K
  | .index => ℕ
  | .flag => Bool
  | .arr n x => Vector (x.V K) n
  | .pair x y => x.V K × y.V K

@[reducible] def Yield.shape : Yield → Shape
  | .one x => x
  | .rows n x => .arr n x

variable {K : Type}

/-- Interpret array contents by their mathematical graph. -/
def Shape.view : (a : Shape) → a.V K → a.w K
  | .num, x => x
  | .index, x => x
  | .flag, x => x
  | .arr _ el, x => fun i => el.view (x.get i)
  | .pair a b, x => (a.view x.1, b.view x.2)

namespace Tape
variable [Field K] [DecidableEq K]

/-- The concrete semantics performs every lookup in a vector, appending
    to a fresh result in each pass over a table. -/
def exec (h : K → ℕ) : {A : Shape} → {Y : Yield} → Tape A Y → A.V K → Run (Y.shape.V K)
  | _, _, .arg, x => .pure x
  | _, _, .fst, x => .pure x.1
  | _, _, .snd, x => .pure x.2
  | _, _, .seq p q, x => (exec h p x).bind (exec h q)
  | _, _, .pair p q, x =>
      (exec h p x).bind fun a => (exec h q x).bind fun b => .pure (a,b)
  | _, _, .zero, _ => .step (0 : K) 1 (h 0)
  | _, _, .keep p q, x => (exec h p x).bind fun y => exec h q (x,y)
  | _, _, .one, _ => .step (1 : K) 1 (h 1)
  | _, _, .flag b, _ => .step b
  | _, _, .number n, _ => .step n
  | _, _, .plus p q, x =>
      (exec h p x).bind fun u => (exec h q x).bind fun v => .step (u+v)
  | _, _, .minus p q, x =>
      (exec h p x).bind fun u => (exec h q x).bind fun v => .step (u-v)
  | _, _, .le p q, x =>
      (exec h p x).bind fun u => (exec h q x).bind fun v => .step (decide (u ≤ v))
  | _, _, .isZero p, x => (exec h p x).bind fun u => .step (decide (u = 0))
  | _, _, .cond p q r, x =>
      (exec h p x).bind fun u =>
        (Run.step ()).bind fun _ => if u then exec h q x else exec h r x
  | _, _, .op o p q, x =>
      (exec h p x).bind fun u => (exec h q x).bind fun v =>
        let z := o.eval u v
        .step z o.cost (h z)
  | _, _, .fetch p i, x => (exec h p x).bind fun a => .step (a.get i) 2
  | _, _, .nil, _ => .pure #v[]
  | _, _, .snoc ps q, x =>
      (exec h ps x).bind fun v => (exec h q x).bind fun a => .step (v.push a) 2
  | _, _, .tab ps, x => exec h (Y := .rows _ _) ps x

variable {A B : Shape} {Y : Yield}

def standard (h : K → ℕ) (x : A.w K) : {Y : Yield} → Target A Y → Run (Y.shape.w K)
  | .one _, p => p.run h x
  | .rows _ _, p => .tab fun i => (p i).run h x

private theorem sup_last {n : ℕ} (f : Fin (n+1) → ℕ) :
    Finset.univ.sup f =
      max (Finset.univ.sup fun i : Fin n => f i.castSucc) (f (Fin.last n)) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    cases i using Fin.lastCases with
    | last => exact le_max_right .. 
    | cast i => exact le_max_of_le_left (Finset.le_sup
        (f := fun j : Fin n => f j.castSucc) (Finset.mem_univ i))
  · exact max_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.le_sup (Finset.mem_univ _))

omit [Field K] [DecidableEq K] in
private theorem view_last {n : ℕ} (x : Vector (B.V K) n) (y : B.V K) :
    Shape.view (.arr (n+1) B) (x.push y) (Fin.last n) = B.view y := by
  change B.view (x.push y)[n] = _
  rw [Vector.getElem_push_eq]

omit [Field K] [DecidableEq K] in
private theorem view_cast {n : ℕ} (x : Vector (B.V K) n) (y : B.V K) (i : Fin n) :
    Shape.view (.arr (n+1) B) (x.push y) i.castSucc = Shape.view (.arr n B) x i := by
  change B.view (x.push y)[i.val] = B.view x[i.val]
  rw [Vector.getElem_push_lt i.isLt]

theorem agrees (h : K → ℕ) (p : Tape A Y) (x : A.V K) :
    let r := p.exec h x
    let s := standard (A := A) (Y := Y) h (A.view x) p.code
    Y.shape.view r.val = s.val ∧ r.work = s.work ∧ r.peak = s.peak := by
  induction p with
  | arg | fst | snd | zero | one | number | flag => exact ⟨rfl,rfl,rfl⟩
  | seq a b ha hb =>
    dsimp only [Yield.shape, standard] at ha hb ⊢
    simp only [exec, code, Code.run, Run.bind, ha x, hb, and_self]
  | pair a b ha hb =>
    dsimp only [Yield.shape, standard] at ha hb ⊢
    simp only [exec, code, Code.run, Run.bind, Run.pure, Shape.view, ha x, hb x, and_self]
  | keep a b ha hb =>
    dsimp only [Yield.shape, standard] at ha hb ⊢
    simp only [exec, code, Code.run, Run.bind, ha x, hb, Shape.view, and_self]
  | isZero a ha =>
    dsimp only [Yield.shape, standard, Shape.view] at ha ⊢
    simp only [exec, code, Code.run, Run.bind, Run.step, ha x, and_self]
  | cond a b c ha hb hc =>
    dsimp only [Yield.shape, standard, Shape.view] at ha hb hc ⊢
    simp only [exec, code, Code.run, Run.bind, Run.step, ha x]
    split <;> simp_all only [hb x, hc x, and_self]
  | plus a b ha hb | minus a b ha hb | le a b ha hb | op _ a b ha hb =>
    dsimp only [Yield.shape, standard, Shape.view] at ha hb ⊢
    simp only [exec, code, Code.run, Run.bind, Run.step, ha x, hb x, and_self]
  | fetch a i ha =>
    dsimp only [Yield.shape, standard] at ha ⊢
    simp only [exec, code, Code.atIdx, Code.run, Run.bind, Run.step, Nat.max_zero,
      ← (ha x).1, (ha x).2.1, (ha x).2.2, and_self]
    exact ⟨rfl,trivial⟩
  | nil =>
    dsimp only [Yield.shape, standard, Run.tab, exec, Run.pure]
    exact ⟨funext fun i => Fin.elim0 i, by simp, by simp⟩
  | snoc a b ha hb =>
    dsimp only [Yield.shape, standard, Run.tab] at ha hb ⊢
    simp only [exec, code, Run.bind, Run.step, Nat.max_zero]
    refine ⟨?_,?_,?_⟩
    · funext i
      cases i using Fin.lastCases with
      | last => rw [view_last, Fin.lastCases_last, (hb x).1]
      | cast i => rw [view_cast, Fin.lastCases_castSucc, (ha x).1]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, (ha x).2.1, (hb x).2.1]
    · rw [sup_last]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, (ha x).2.2, (hb x).2.2]
  | tab a ha => exact ha x

end Tape
end Rank2.UniformMM
