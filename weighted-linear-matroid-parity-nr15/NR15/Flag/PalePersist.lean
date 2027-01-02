import NR15.Flag.PaleFiber

/-! Invariance of ranks, labels and probe vectors on the selected set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Counter
open NR53 NR15.Run Finset NR15.Root.DNS NR15.Root.DNS.RangeCheck Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j n m a k : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d D : Ledger F N L}

variable {C : ℕ → Fin N → F} {V : ℕ → Finset L} {r : Mem ℤ} {p q : ℤ}
    (t : Fringe.Shape d D k n C V r p q)
    {X : Fin N → F}


include t

theorem old (i : D.Slot) (w : enabled D i) :
    ∃ j, enabled d j ∧ place D.n i = place d.n j ∧ D.issues i = d.issues j ∧
    extra X D.column i = extra X d.column j := by
  rcases i with _|i
  · exact ⟨none,.inl rfl,rfl,rfl,rfl⟩
  obtain ⟨j,h,z⟩ := t.tint i (w.resolve_left (Option.some_ne_none _))
  have u := t.right i j h
  refine ⟨some j,.inr z,?_,u.2.1,u.1⟩
  rw [place,place,h,t.size,Nat.add_sub_add_left]

theorem retained :
    visible D = visible d := by
  ext j
  constructor
  · intro u
    obtain ⟨i,m,rfl⟩ := mem_image.mp u
    obtain ⟨k,v,w,_⟩ := old t (X:=0) _ (mem_filter.mp m).2
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,v⟩,w.symm⟩
  intro u
  obtain ⟨_|j,m,rfl⟩ := mem_image.mp u
  · exact accept none (.inl rfl)
  have z : d.tint j = 1 := (mem_filter.mp m).2.resolve_left (Option.some_ne_none _)
  obtain ⟨i,h⟩ := t.exists_old j
  exact mem_image.mpr ⟨some i,mem_filter.mpr ⟨mem_univ _,
    .inr ((t.right i j h).2.2.1.trans z)⟩,
    by rw [place,place,h,t.size,Nat.add_sub_add_left]⟩

theorem recorded (i : D.Slot) (w : enabled D i) :
    labels d (place D.n i) = D.issues i := by
  obtain ⟨j,_,r,u,_⟩ := old t (X:=0) i w
  rw [r,label,u]

end NR15.Flag.Ordered.Pale.Counter

