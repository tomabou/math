import NR15.Last.Clear

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open NR53.Elim

/-- Only the live rows are needed in order to test any relation on
the first labels. A column eliminated in the upper half is identically
zero on the lower half. -/
theorem live_relation (hw : w ≤ t) (hj : ∀ a, j a < w)
    (h : Captures (2^d) l X (solve w t d X).1 j)
    (g : OnLive l w X (solve w t d X).1 j c) :
    Elim.Relation (2^d) X j c := by
  induction d generalizing l X with
  | zero =>
    intro i hi
    have ei : i = 0 := by simpa using hi
    subst i
    by_cases p : 0 < l
    · rcases find_spec w (X 0) with ⟨_,z⟩|⟨a,_⟩
      · exact sum_eq_zero fun k _ => by rw [z _ (hj k),zero_mul]
      · exact g 0 p a
    · apply sum_eq_zero
      intro k _
      rcases h (by simp;omega) k with z|⟨i,hi,_⟩
      · rw [z _ (by decide),zero_mul]
      · omega
  | succ d ih =>
    let n := 2^d
    let B := solve w t d X
    let R := reduce n w t (lower n t X) B
    let D := solve w t d R
    rw [pow_succ,Nat.mul_two] at h ⊢
    change Captures (n+n) l X (unite n w t B D).1 j at h
    change OnLive l w X (unite n w t B D).1 j c at g
    obtain ⟨a,b⟩ := solve_spec d hw X
    obtain ⟨e,f⟩ := split_captures hw hj a b h
    have p : Elim.Relation n X j c := ih e fun i hi ha => by
      apply g i (lt_min_iff.mp hi).1
      exact ((stack_top (B.1,reduce n w t B.2 D) D (lt_min_iff.mp hi).2 t).1).trans_lt ha
    have hjt := fun k => (hj k).trans_le hw
    have a' : Elim.Relation n B.2 j c := (a j hjt c).mp p
    apply (split_relation X n c hjt).mpr
    refine ⟨p,(reduce_relation w _ hjt a').mp (ih f ?_)⟩
    intro i hi ha
    by_cases hv : i < n
    · have y := g (n+i) (by omega) (by
        exact ((stack_bottom (B.1,reduce n w t B.2 D) D hv t).1).trans_lt ha)
      rw [reduced_dot _ _ hjt a' hv]
      simpa only [lower,rectangle_in _ hv (hjt _)] using y
    · apply sum_eq_zero
      intro k _
      simp [reduce,rectangle,tab,hv]

theorem cover_relation (hw : w ≤ t) (hj : ∀ a, j a < w)
    (h : ∀ a, ∃ i < l, (eliminate n w t X).1 i = j a)
    (g : OnLive l w X (eliminate n w t X).1 j c)
    (hl : l ≤ n) : Elim.Relation n X j c := by
  apply (padded_rel (fun k => (hj k).trans_le hw)).mpr
  apply live_relation (hw.trans (Nat.le_add_right _ n)) hj
  · exact fun _ a => Or.inr (h a)
  · intro i hi ha
    simpa only [rectangle_in _ (hi.trans_le hl) ((hj _).trans_le hw)] using g i hi ha


end NR15.Last
