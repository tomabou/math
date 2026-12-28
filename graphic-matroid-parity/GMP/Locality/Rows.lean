import GMP.Locality.Control

/-!
# Writes, append and exchange

A write has no new dependence on the old value. Exchanging a row
can expose one new position, even when the row owns other tables.
-/

namespace GMP.Execution.Locality

open Ownership ScalarTrace

variable {F X : Type} {all : Visible F} {s : Finset ℕ}
  {a : Layout F X} {u v : Array X} {x y : X}

theorem Agree.write (r : Agree all s (.table a) u v)
    (z : Agree all s a x y) (j : ℕ) :
    Agree all s (.table a) (u.setIfInBounds j x) (v.setIfInBounds j y) := by
  refine ⟨by simp only [Array.size_setIfInBounds,r.size],?_⟩
  intro i hit p q
  simp only [Array.size_setIfInBounds] at p q
  rw [Array.getElem_setIfInBounds p,Array.getElem_setIfInBounds q]
  split
  · exact z
  exact r.2 i hit p q

theorem Agree.push (r : Agree all s (.table a) u v) (z : Agree all s a x y) :
    Agree all s (.table a) (u.push x) (v.push y) := by
  refine ⟨by simp only [Array.size_push,r.size],?_⟩
  intro i hit p q
  rw [Array.getElem_push,Array.getElem_push]
  have := r.size
  split <;> split
  · exact r.2 i hit _ _
  · omega
  · omega
  exact z

theorem Agree.exchange (r : Agree all s (.table a) u v) (z : Agree all s a x y)
    {j : ℕ} (hit : j ∈ s) (p : j < u.size) (q : j < v.size) :
    Agree all s (.pair (.table a) a) (u.set j x p,u[j]) (v.set j y q,v[j]) := by
  refine Agree.pair ?_ (r.get hit p q)
  simpa only [Array.setIfInBounds,p,q,dite_eq_left] using r.write z j

theorem append (d : Format F true X) :
    Supported all (.pair (.table a) a) (.table a) (ScalarTrace.extend d) := by
  apply Supported.fixed
  intro t x y r
  simp only [ScalarTrace.extend,Format.access_eq]
  exact ⟨r.left.push r.right,trivial⟩

theorem exchange (d : Format F true X) :
    Supported all (.pair .index (.pair (.table a) a))
      (.pair (.table a) a) (ScalarTrace.replace d) := by
  apply Supported.single Prod.fst
  · intro x
    unfold ScalarTrace.replace
    split <;> simp only [List.count_cons_self] <;> exact Nat.succ_pos _
  intro t x y r hit
  have i : x.1 = y.1 := r.left
  have cells := r.right.left
  simp only [ScalarTrace.replace,← i,Format.access_eq]
  split
  next p =>
    have q := p.trans_eq cells.size
    rw [dite_eq_left q]
    exact ⟨cells.exchange r.right.right hit p q,rfl⟩
  next p =>
    have q : ¬x.1 < y.2.1.size := fun e => p (e.trans_eq cells.size.symm)
    rw [dite_eq_right q]
    exact ⟨r.right,rfl⟩

end GMP.Execution.Locality
