import FastLDMI.Odd.Readout
import FastLDMI.Frontier.Readout

/-!
# A distinguished trial axis

Any one-dimensional kernel of a principal restriction with a
distinguished axis is a bordered line after deleting that axis.
The border column is read from the same matrix.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur
open scoped Matrix
noncomputable section

variable {K V U : Type} [Field K] [Fintype V] [DecidableEq V]
  {A : Matrix V V K} {z x : V → K} {a : K} {J : Finset V} {r : V}

def PrincipalLine (A : Matrix V V K) (J : Finset V) :=
  ∃ z, Null A J z ∧ z ≠ 0 ∧ ∀ x, Null A J x → ∃ c : K, x = c • z

def augment (r : V) (z : V → K) (a : K) := z + a • Star.unitVec K r

def strip (r : V) (z : V → K) := z - z r • Star.unitVec K r

omit [Fintype V] in
theorem strip_join (r : V) (x : V → K) : augment r (strip r x) (x r) = x := sub_add_cancel ..

omit [Fintype V] in
theorem aug_axis (h : r ∉ J) (s : Supp J z) (a : K) : augment r z a r = a := by
  simp [augment,s _ h]

omit [Fintype V] in
theorem aug_off (z : V → K) (a : K) {j : V} (h : j ≠ r) :
    augment r z a j = z j := by simp [augment,Ne.symm h]

omit [Fintype V] in
theorem aug_nonzero (h : r ∉ J) (s : Supp J z) (e : z ≠ 0 ∨ a ≠ 0) :
    augment r z a ≠ 0 := by
  intro g
  have u : a = 0 := (aug_axis h s a).symm.trans (congrFun g r)
  have w : z = 0 := by simpa [augment,u] using g
  exact e.elim (fun n => n w) (fun n => n u)

theorem aug_mv (A : Matrix V V K) (r : V) (z : V → K) (a : K) :
    A *ᵥ augment r z a = A *ᵥ z + a • (Aᵀ r) := by
  rw [augment,mulVec_add,mulVec_smul]
  simp [Star.unitVec]
  rfl

theorem aug_equiv (v : Alt A) (h : r ∉ J) (s : Supp J z) (a : K) :
    Null A (insert r J) (augment r z a) ↔ Border A J (Aᵀ r) z a := by
  have eq (i) : mv A (augment r z a) i = (A *ᵥ z) i + a*(Aᵀ r i) :=
    congrFun (aug_mv ..) i
  have last : mv A (augment r z a) r = - (Aᵀ r ⬝ᵥ z) := by
    rw [eq,transpose_apply,v.diag,mul_zero,add_zero,Star.transposed v]
    change A r ⬝ᵥ z = - ((-A r) ⬝ᵥ z)
    rw [neg_dotProduct,neg_neg]
  constructor
  · intro x
    refine ⟨s,fun j y => (eq j).symm.trans (x.2 j (mem_insert_of_mem y)),?_⟩
    exact neg_eq_zero.mp (last.symm.trans (x.2 _ (mem_insert_self ..)))
  · intro x
    constructor
    · intro i e
      have q := not_or.mp (mt mem_insert.mpr e)
      rw [aug_off _ _ q.1,s _ q.2]
    · intro i e
      rcases mem_insert.mp e with rfl|hi
      · rw [last,x.last,neg_zero]
      · rw [eq]; exact x.eq _ hi

omit [Fintype V] in
theorem strip_support (s : Supp (insert r J) x) : Supp J (strip r x) := by
  intro i e
  by_cases y : i = r
  · subst i; simp [strip]
  · simp [strip,s i (by simp [e,y]),Ne.symm y]

theorem principal_border (v : Alt A) (h : r ∉ J) (t : PrincipalLine A (insert r J)) :
    BorderedLine A J (Aᵀ r) := by
  obtain ⟨x,u,z,n⟩ := t
  refine ⟨strip r x,x r,(aug_equiv v h (strip_support u.1) _).mp (by rw [strip_join]; exact u),
    ?_,fun w b p => ?_⟩
  · by_contra! q
    have e := strip_join r x
    rw [q.1,q.2] at e
    exact z (by simpa [augment] using e.symm)
  · obtain ⟨c,e⟩ := n _ ((aug_equiv v h p.supp _).mpr p)
    have y : b = c * x r := (aug_axis h p.supp b).symm.trans (congrFun e r)
    refine ⟨c,?_,y⟩
    rw [augment,y] at e
    rw [strip,smul_sub,smul_smul,← e,add_sub_cancel_right]

end
end FastLDMI.Odd
