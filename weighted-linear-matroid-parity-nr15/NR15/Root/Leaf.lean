import NR15.Root.Factor

/-! Auxiliary sockets. The row of d touches just u, with coefficient +1.
The column carries -1, also in characteristic two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Schur
open NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B C : Matrix I I F} {Q R S T : Finset I} {d u : I}

structure Socket (A : Matrix I I F) (d u : I) : Prop where
  ne : d ≠ u
  row : ∀ i, A d i = if i = u then 1 else 0
  col : ∀ i, A i d = if i = u then -1 else 0

theorem Socket.of_alt (h : Alt A) (r : ∀ i, A d i = if i = u then 1 else 0) :
    Socket A d u := by
  refine ⟨?_,r,?_⟩
  · intro e
    have := r d
    rw [h.diagonal,e,ite_eq_left rfl] at this
    exact zero_ne_one this
  intro i
  rw [h.entry,r]
  split <;> simp

theorem Socket.at_row (a : Socket A d u) (x : I → F) : (A *ᵥ x) d = x u := by
  change (∑ i, A d i * x i) = x u
  simp [a.row,ite_mul]

theorem Socket.at_col (a : Socket A d u) (c : F) (i : I) :
    (A *ᵥ (Pi.single d c)) i = if i = u then -c else 0 := by
  simp only [mulVec_single,Pi.smul_apply,Matrix.col_apply,a.col]
  split <;> simp

theorem Socket.clear (a : Socket A d u) (dis : Disjoint ({d,u} : Finset I) T) :
    Eliminated A {d,u} A T := by
  have d' : d ∈ ({d,u} : Finset I) := by simp
  have u' : u ∈ ({d,u} : Finset I) := by simp
  refine ⟨dis,?_,?_⟩
  · intro x h z
    have xu : x u = 0 := (a.at_row x).symm.trans (z _ d')
    have e : x = Pi.single d (x d) := by
      funext i
      by_cases di : i = d
      · subst i; simp
      rw [Pi.single_eq_of_ne di]
      by_cases ui : i = u
      · exact ui ▸ xu
      exact h _ (by simp [di,ui])
    have xd := z _ u'
    rw [e,a.at_col,ite_eq_left rfl,neg_eq_zero] at xd
    rw [e,xd,Pi.single_zero]
  intro y h
  let c := (A *ᵥ y) u
  refine ⟨Pi.single d c,On.single d' _,?_,?_⟩
  · intro i hi
    rw [mulVec_add,Pi.add_apply,a.at_col]
    rcases mem_insert.mp hi with rfl | z
    · rw [a.at_row,h u (fun t => disjoint_left.mp dis u' t),ite_eq_right a.ne,zero_add]
    rw [mem_singleton.mp z,ite_eq_left rfl]
    exact add_neg_cancel _
  intro i hi
  have ne : i ≠ u := fun q => disjoint_left.mp dis (q.symm ▸ u') hi
  rw [mulVec_add,Pi.add_apply,a.at_col,ite_eq_right ne,add_zero]

/-- Mandatory pivot blocks may be reassociated in either direction.
The proof needs no nonsingularity assumption about the remaining
block in the new order. -/
theorem Eliminated.factor_out (a : Eliminated A Q B (R ∪ S))
    (d : Disjoint R S) :
    Eliminated A (Q ∪ R) C S ↔ Eliminated B R C S := by
  constructor
  · intro e
    have b := (a.union_iff subset_union_left).mp e.regular
    have f := a.chain (canonical b d) subset_union_left subset_union_right
    exact of_residual b d (fun _ i _ j => e.unique f i j)
  exact fun b => a.chain b subset_union_left subset_union_right

theorem Socket.remove (a : Socket A d u) (h : Eliminated A Q B S)
    (sd : d ∈ Q) (su : u ∈ Q) :
    Eliminated A (Q \ {d,u}) B S := by
  have sub : ({d,u} : Finset I) ⊆ Q := insert_subset sd (singleton_subset_iff.mpr su)
  have avail : Disjoint ({d,u} : Finset I) ((Q \ {d,u}) ∪ S) := by
    refine disjoint_union_right.mpr ⟨?_,h.away.mono_left sub⟩
    exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp y).2 x
  apply ((a.clear avail).factor_out (h.away.mono_left sdiff_subset)).mp
  rwa [union_sdiff_of_subset sub]

/-- The column of a surviving socket is a single column of the left
factor, with no separate inverse application. -/
theorem Socket.column (a : Socket A d u) (h : Eliminated A Q B S)
    (uQ : u ∈ Q) (hd : d ∈ S) {i : I} (hi : i ∈ S) :
    B i d = left A Q i ⟨u,uQ⟩ := by
  have n : i ≠ u := fun e => disjoint_left.mp h.away (e.symm ▸ uQ) hi
  have col (k : ↥Q) : rows A Q k d = if k = ⟨u,uQ⟩ then -1 else 0 := by
    change A k.val d = _
    simp [a.col,Subtype.ext_iff]
  rw [h.factor hi hd,Matrix.mul_apply,a.col,ite_eq_right n]
  simp [col,mul_ite]

theorem Socket.row_factor (a : Socket A d u) (uQ : u ∈ Q) (j : ↥Q) :
    left A Q d j = (block A Q)⁻¹ ⟨u,uQ⟩ j := by
  have row (k : ↥Q) : cols A Q d k = if k = ⟨u,uQ⟩ then 1 else 0 := by
    change A d k.val = _
    simp [a.row,Subtype.ext_iff]
  rw [left,Matrix.mul_apply]
  simp [row,ite_mul]

theorem Socket.both {b v : I} (a : Socket A d u) (z : Socket A b v)
    (h : Eliminated A Q B S) (uQ : u ∈ Q) (vQ : v ∈ Q) (hd : d ∈ S) (hb : b ∈ S) :
    B d b = (block A Q)⁻¹ ⟨u,uQ⟩ ⟨v,vQ⟩ :=
  (z.column h vQ hb hd).trans (a.row_factor uQ _)

end NR15.Root.Schur
