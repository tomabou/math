import Rank2.ShiftTables
import Rank2.Join

/-! A moved pivot is still a selected inverse of the same coordinates, even
when the numerical rank has increased. Extra pivots use disjoint rows and
columns. This prevents height estimates from being iterated on each update. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Transfer
open Matrix

variable {I J T K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
    {A : Matrix I J K} {P D : Matrix J I K} {U : Matrix I T K} {V : Matrix T J K}
    {X S : Matrix T T K} {r s : ℕ}
    {f : Fin r ↪ I} {g : Fin r ↪ J} {u : Fin s ↪ I} {v : Fin s ↪ J}

structure Selected (A : Matrix I J K) (P : Matrix J I K) (f : Fin r ↪ I) (g : Fin r ↪ J) :
    Prop where
  offRow : ∀ j ∉ Set.range g, ∀ i, P j i = 0
  offCol : ∀ i ∉ Set.range f, ∀ j, P j i = 0
  onRows : (A*P).submatrix f f = 1

theorem selected (h : Elim.Pinned A P f g) : Selected A P f g :=
  ⟨h.offRow,h.offCol,h.onRows⟩

omit [Fintype I] in
theorem Selected.onRow (h : Selected A P f g) [DecidableEq I] (a : Fin r) (i : I) :
    (A*P) (f a) i = (1 : Matrix I I K) (f a) i := by
  by_cases hi : i ∈ Set.range f
  · obtain ⟨b,rfl⟩ := hi
    have he : (A*P) (f a) (f b) = (1 : Matrix (Fin r) (Fin r) K) a b :=
      congrArg (fun M => M a b) h.onRows
    simp [he, Matrix.one_apply]
  · have ha : f a ≠ i := fun e => hi ⟨_,e⟩
    simp [ha, Matrix.mul_apply, h.offCol i hi]

theorem Selected.outer (h : Selected A P f g) : P*A*P = P := by
  classical
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k, P j k * (1 : Matrix I I K) k i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ Set.range f
      · obtain ⟨a,rfl⟩ := hk
        rw [h.onRow]
      · rw [h.offCol k hk,zero_mul,zero_mul]
    _ = _ := by simp [Matrix.one_apply]

theorem Selected.pinned (h : Selected A P f g) : Elim.Pinned (A*P*A) P f g := by
  have e : A*P*A*P = A*P := by
    rw [Matrix.mul_assoc A P A, Matrix.mul_assoc,h.outer]
  refine ⟨h.offRow,h.offCol,by rw [e,h.onRows],?_⟩
  rw [e, ← Matrix.mul_assoc, ← Matrix.mul_assoc,e]

omit [Fintype T] in
theorem Selected.row_mul (h : Selected A P f g) (a : Fin r) (B : Matrix I T K) (b : T) :
    (A*P*B) (f a) b = B (f a) b := by
  classical
  rw [Matrix.mul_apply]
  simp [h.onRow, Matrix.one_apply]

theorem Selected.move (ha : Selected A P f g) (hs : Resolves (feedback P U V) X S) :
    Selected (shift A U X V) (keep P U V S) f g := by
  refine ⟨?_,?_,?_⟩
  · intro j hj i
    simp [keep,Matrix.mul_apply, ha.offRow j hj]
  · intro i hi j
    rw [keep,Matrix.sub_apply,ha.offCol i hi,Matrix.mul_apply]
    simp [ha.offCol i hi]
  · have hl (a : Fin r) (t : T) : Compress.left A P U (f a) t = 0 := by
      rw [Compress.left,← Matrix.mul_assoc,Matrix.sub_apply,ha.row_mul,sub_self]
    rw [shift_keep A hs,← ha.onRows]
    ext a b
    simp [Matrix.mul_apply,hl]

theorem Selected.separate_cols (ha : Selected A P f g)
    (hd : Elim.Pinned (residual A P) D u v) (a : Fin r) (b : Fin s) : g a ≠ v b := by
  refine Elim.separate (B := A) (Q := D) (u := u) ha.pinned ?_ a b
  show Elim.Pinned (Elim.residual (A*P*A) P A) D u v
  unfold Elim.residual
  have e : A*P*(A*P*A) = A*P*A := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc A P A, Matrix.mul_assoc A,
      ha.outer,Matrix.mul_assoc]
  rw [e]
  exact hd

theorem Selected.separate_rows (ha : Selected A P f g)
    (hd : Elim.Pinned (residual A P) D u v) (a : Fin r) (b : Fin s) : f a ≠ u b := by
  intro e
  have hz : (residual A P * D) (u b) (u b) = 0 := by
    rw [← e, residual, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_assoc (A*P),ha.row_mul,sub_self]
  have hone : (residual A P * D) (u b) (u b) = 1 :=
    (congrArg (fun M => M b b) hd.onRows).trans (one_apply_eq b)
  exact one_ne_zero (hone.symm.trans hz)


theorem Selected.extend (ha : Selected A P f g)
    (hd : Elim.Pinned (residual A P) D u v) :
    Elim.Pinned A (finish A P D) (Elim.colMap f u (ha.separate_rows hd))
      (Elim.colMap g v (ha.separate_cols hd)) := by
  classical
  refine ⟨?_,?_,?_,finish_exact hd.exact⟩
  · intro j hj i
    have hg : j ∉ Set.range g := by
      rintro ⟨a,rfl⟩
      exact hj ⟨_, Elim.colMap_inl _ _ _ a⟩
    have hv : j ∉ Set.range v := by
      rintro ⟨a,rfl⟩
      exact hj ⟨_, Elim.colMap_inr _ _ _ a⟩
    rw [finish,Matrix.mul_assoc (D - P*A*D)]
    simp only [Matrix.sub_apply,Matrix.add_apply,ha.offRow j hg,hd.offRow j hv,
      Matrix.mul_assoc]
    simp [Matrix.mul_apply,ha.offRow j hg,hd.offRow j hv]
  · intro i hi j
    have hf : i ∉ Set.range f := by
      rintro ⟨a,rfl⟩
      exact hi ⟨_, Elim.colMap_inl _ _ _ a⟩
    have hu : i ∉ Set.range u := by
      rintro ⟨a,rfl⟩
      exact hi ⟨_, Elim.colMap_inr _ _ _ a⟩
    simp [finish,Matrix.mul_apply,ha.offCol i hf,hd.offCol i hu]
  · let w := Elim.colMap f u (ha.separate_rows hd)
    have hw (i : Fin (r+s)) (j : I) : (A*finish A P D) (w i) j =
        (1 : Matrix I I K) (w i) j := by
      rw [ap_finish]
      obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
      cases a with
      | inl a =>
        have e (t : J) : residual A P (f a) t = 0 := by
          rw [residual,Matrix.sub_apply,ha.row_mul,sub_self]
        have ee (t : I) : (residual A P * D) (f a) t = 0 := by
          simp [Matrix.mul_apply,e]
        rw [show w (finSumFinEquiv (.inl a)) = f a from Elim.colMap_inl _ _ _ a,
          Matrix.sub_apply,Matrix.add_apply,ha.onRow,ee,Matrix.mul_assoc (residual A P * D),
          Matrix.mul_apply]
        simp [ee]
      | inr a =>
        rw [show w (finSumFinEquiv (.inr a)) = u a from Elim.colMap_inr _ _ _ a,
          Matrix.sub_apply,Matrix.add_apply,hd.onRow,Matrix.mul_assoc (residual A P * D),
          hd.row_mul]
        abel
    ext a b
    change (A*finish A P D) (w a) (w b) = _
    rw [hw]
    simp [Matrix.one_apply]

theorem pivot_update (ha : Elim.Pivot A r P) (hs : Resolves (feedback P U V) X S)
    (hd : Elim.Pivot (Compress.left A P U * S * Compress.right A P V) s D) :
    Elim.Pivot (shift A U X V) (r+s) (finish (shift A U X V) (keep P U V S) D) := by
  have he := shift_residual A hs
  rw [show residual A P = 0 by rw [residual,ha.exact,sub_self],zero_add] at he
  rw [← he] at hd
  obtain ⟨f,g,h⟩ := ha
  obtain ⟨u,v,h'⟩ := hd
  exact ⟨_,_,((selected h).move hs).extend h'⟩

end Rank2.Transfer
