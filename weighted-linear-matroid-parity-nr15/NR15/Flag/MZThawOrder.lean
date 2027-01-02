import NR15.Flag.MZBlack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 Finset NR53.Wedge.Spin.Deferred.Nested NR15.Run
open NR53.Branched (rowBits)

variable {n : ℕ} {A B : Mem Bool} {l w : Mem ℕ} {e : Fin n ≃ Fin n}
    {F : Type} [Field F] [DecidableEq F] {ι : Type*} {W : ι → ℝ}

/-- The intermediate coordinates agree with the old hidden coordinates.
Outside those positions they map to the corresponding visible coordinate
of the new layout, in the order of the visible coordinates. -/
def thaw (n : ℕ) (A B : Mem Bool) (_l w : Mem ℕ) : Mem ℕ × Mem ℕ :=
  let a := (black n A).2.2
  let b := (black n B).2.1
  let t := tab 0 n (fun i => if A i then w i else b (a i))
  (t,Refine.last t n)

theorem thaw_ready (v : Cycle.Indices e l w) (h : ∀ i : Fin n, B i.val = A (e i).val) :
    ∃ u : Fin n ≃ Fin n, Cycle.Indices u (thaw n A B l w).1 (thaw n A B l w).2 ∧
      (∀ i : Fin n, B (u i).val = A i.val) ∧
      (∀ i : Fin n, A i.val = true → e (u i) = i) ∧
      ∀ i j : Fin n, A i.val = false → A j.val = false → (u i < u j ↔ i < j) := by
  have count : (black n B).1 = (black n A).1 := by
    rw [black_count,black_count]
    apply card_bij (fun i _ => e i)
    · intro i a
      exact mem_filter.mpr ⟨mem_univ _,(h i).symm.trans (mem_filter.mp a).2⟩
    · intro i _ j _ eq
      exact e.injective eq
    intro j a
    refine ⟨e.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩, e.apply_symm_apply _⟩
    rw [h,Equiv.apply_symm_apply]
    exact (mem_filter.mp a).2
  let s := (ordered n A).symm.trans (ordered n B)
  have right (i : Fin n) : B (s i).val = A i.val := by
    have t := congrFun (black_tint n B) ((ordered n A).symm i)
    rw [count,← black_tint,Function.comp_apply,Function.comp_apply,Equiv.apply_symm_apply] at t
    exact t
  let f := fun i : Fin n => if A i.val then e.symm i else s i
  have matchF (i : Fin n) : B (f i).val = A i.val := by
    unfold f
    split
    · rw [h,Equiv.apply_symm_apply]
    exact right i
  have inj : Function.Injective f := by
    intro i j a
    have eq : A i.val = A j.val := (matchF i).symm.trans ((congrArg
      (fun z : Fin n => B z.val) a).trans (matchF j))
    unfold f at a
    rw [eq] at a
    split at a
    · exact e.symm.injective a
    exact s.injective a
  let u := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have dir (i : Fin n) : (thaw n A B l w).1 i.val = (u i).val := by
    simp only [thaw,tab_in _ _ i.isLt,v.back,(black_code n A).back,(black_code n B).direct]
    change (if A i.val then _ else _) = (f i).val
    unfold f
    split <;> rfl
  have c := indexed (e:=u) dir
  refine ⟨u,⟨dir,c.back⟩,matchF,?_,?_⟩
  · intro i a
    change e (f i) = i
    unfold f
    rw [ite_eq_left a,Equiv.apply_symm_apply]
  intro i j a b
  change f i < f j ↔ i < j
  simp only [f,a,b,Bool.false_eq_true,ite_false]
  have d : B (s i).val = B (s j).val := by rw [right,right,a,b]
  rw [←black_order _ B _ _ d]
  simp only [s,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact black_order _ A _ _ (a.trans b.symm)

end NR15.Flag.Macro.Migrate
