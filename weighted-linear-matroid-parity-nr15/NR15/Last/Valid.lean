import NR15.Last.Minor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open RangeCheck

def forces (A : Grid F) (P Q : Finset ℕ) (s : Stack) :=
  ∀ {k : ℕ} (j : Fin k → ℕ) (c : Fin k → F), (∀ a, j a ∈ Q) →
    (∀ i < s.1, ∑ a, A (s.2 i) (j a) * c a = 0) →
      ∀ i ∈ P, ∑ a, A i (j a) * c a = 0

structure Valid (A : Grid F) (P Q : Finset ℕ) (u : ℕ) (y : Answer) : Prop where
  count : y.1.1 ≤ u
  rows : ∀ i < y.1.1, y.1.2 i ∈ P
  cols : ∀ i < y.1.1, y.2 i ∈ Q
  good : ∀ k ≤ y.1.1, Regular (pivot A k y.1.2 y.2)
  test : y.1.1 < u → forces A P Q y.1

theorem forces.bound (w : forces A P Q s)
    {i j : Fin k → ℕ} (a : ∀ r, i r ∈ P) (b : ∀ r, j r ∈ Q)
    (h : Regular (Matrix.of (fun p q => A (i p) (j q)))) : k ≤ s.1 := by
  let M := Matrix.of fun (p : Fin s.1) (q : Fin k) => A (s.2 p.val) (j q)
  have inj : Function.Injective M.mulVec := by
    intro x y v
    have l : M.mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub,v,sub_self]
    apply sub_eq_zero.mp
    apply h
    funext r
    exact w j (x-y) b (fun p hp => congrFun l (⟨p,hp⟩ : Fin s.1)) _ (a r)
  have e := linearIndependent_iff_card_eq_finrank_span.mp
    (Matrix.mulVec_injective_iff.mp inj)
  have l := M.rank_le_card_height
  rw [Matrix.rank_eq_finrank_span_cols] at l
  simpa only [Fintype.card_fin] using e.le.trans l

theorem listed (s : Stack) (v : ∀ i < s.1, s.2 i ∈ P)
    (d : Function.Injective (fun i : Fin s.1 => s.2 i.val)) :
    support s ⊆ P ∧ Stack.Lists s (support s) := by
  have eq : Set.InjOn s.2 (range s.1) := by
    intro i hi j hj e
    exact congrArg Fin.val (d (a₁:=⟨i,mem_range.mp hi⟩) (a₂:=⟨j,mem_range.mp hj⟩) e)
  exact ⟨image_subset_iff.mpr (fun i hi => v i (mem_range.mp hi)),rfl,
    by rw [support,card_image_iff.mpr eq,card_range]⟩

theorem Valid.correct (d : Valid A P Q u y) : Correct A P Q u y := by
  have w := d.good _ le_rfl
  have r := (Matrix.linearIndependent_rows_iff_isUnit.mpr
    (regular_iff.mp w)).injective
  have c := (Matrix.mulVec_injective_iff.mp w.inject).injective
  obtain ⟨st,z⟩ := listed _ d.rows fun i j e => r (by
    funext k; simp only [Matrix.row_apply,pivot,Matrix.of_apply,e])
  obtain ⟨st',z'⟩ := listed (y.1.1,y.2) d.cols fun i j e => c (by
    funext k; simp only [Matrix.col_apply,pivot,Matrix.of_apply]; exact congrArg _ e)
  exact ⟨d.count,⟨_,_,st,st',z,z'⟩,d.good,fun e _ g _ _ b f h =>
    (not_le.mpr g) (forces.bound (d.test e) b f h)⟩

theorem Valid.bound (d : Valid A P Q u y) (h : forces A S Q s)
    (r : ∀ i < y.1.1, y.1.2 i ∈ S) : y.1.1 ≤ s.1 :=
  h.bound (i:=fun i : Fin y.1.1 => y.1.2 i.val) (j:=fun j => y.2 j.val)
    (fun i => r _ i.isLt) (fun i => d.cols _ i.isLt) (d.good _ le_rfl)


end NR15.Last
