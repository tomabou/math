import GMP.Panels.Bounded
import GMP.Structures.Auto

/-!
# Tabulating a scalar expression without copying its environment

A read-only expression may refer to other arrays. Tabulation
threads the same environment through all iterations.
-/

namespace GMP.Panels

open GMP.Cost

namespace Columns

variable {X Y K : Type} [Field K] [DecidableEq K] (p : X × ℕ → Run Y) (d : Y)

def fill (z : ℕ × X × Array Y) : Run (X × Array Y) :=
  Cost.bind (p (z.2.1,z.1)) fun y => edit z.2 z.1 y

def create (z : X × ℕ) : Run (X × Array Y) :=
  Cost.bind (extend z z.2 d) fun q => Commit.bounded (fill p) (q.1.2,q.1.1,q.2)

theorem fill_checked (s : Scalar K Y) (h : Expr K p) : Checked K (fill p) := by
  certify_cost

theorem create_checked (s : Scalar K Y) (h : Expr K p) : Checked K (create p d) := by
  certify_cost [Commit.bounded_checked (fill_checked p s h)]

variable {p} {d} {x : X} {c n k : ℕ}

structure Ready (p : X × ℕ → Run Y) (x : X) (n : ℕ) (a : Array Y) : Prop where
  size : a.size = n
  get : ∀ i < n, a[i]? = some (p (x,i)).1

def columns (p : X × ℕ → Run Y) (d : Y) (x : X) (n k : ℕ) :=
  Cost.loop k (fun i s => fill p (i,s)) (x,Array.replicate n d)

theorem initial (d : Y) (cost : ∀ i < n, (p (x,i)).2 ≤ c) (bound : k ≤ n) :
    let z := columns p d x n k
    z.1.1 = x ∧ z.1.2.size = n ∧ (∀ i < k, z.1.2[i]? = some (p (x,i)).1) ∧
      z.2 ≤ 1+(c+4)*k := by
  induction k with
  | zero => exact ⟨rfl,Array.size_replicate,by simp,by simp [columns]⟩
  | succ k ih =>
    obtain ⟨same,size,get,pay⟩ := ih (by omega)
    unfold columns at *
    rw [loop_succ]
    simp only [fill,Cost.bind,edit,Cost.write] at same size get pay ⊢
    simp only [same,Array.size_setIfInBounds,size,true_and]
    refine ⟨?_,?_⟩
    · intro i hi
      rw [Array.getElem?_setIfInBounds]
      by_cases e : k = i
      · subst i; simp [size,show k < n by omega]
      · simpa [e] using get i (by omega)
    · have := cost k bound
      rw [Nat.mul_succ]
      omega

theorem result (d : Y) (cost : ∀ i < n, (p (x,i)).2 ≤ c) :
    let z := create p d (x,n)
    z.1.1 = x ∧ Ready p x n z.1.2 ∧ z.2 ≤ 3+(c+7)*n := by
  obtain ⟨same,size,get,pay⟩ := initial d cost le_rfl
  refine ⟨same,⟨size,get⟩,?_⟩
  change 1+3*n+(columns p d x n n).2 + 1 ≤ _
  rw [Nat.add_mul] at pay ⊢
  omega

end Columns
end GMP.Panels
