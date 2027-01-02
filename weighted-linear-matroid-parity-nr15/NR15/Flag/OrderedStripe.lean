import NR15.Flag.OrderedRevision

/-! A prefix of homogeneous forms is stable under every grade
projection. A change of price therefore forces a genuine switch of
correction source, independent of the previous processing order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}

def stripe (F : Type) [Field F] (s : I → ℤ) (t : ℤ) : (I → F) →ₗ[F] (I → F) where
  toFun x i := if s i = t then x i else 0
  map_add' x y := by ext i; split_ifs <;> simp_all
  map_smul' a x := by ext i; simp

theorem projected (g : solid s b x) :
    stripe F s t x = if b = t then x else 0 := by
  ext j
  change (if s j = t then x j else 0) = _
  split
  next q =>
    by_cases u : x j = 0
    · split <;> simp [u]
    rw [ite_eq_left ((g _ u).symm.trans q)]
  next q =>
    split
    next a => exact (by_contradiction fun h => q ((g _ (Ne.symm h)).trans a))
    rfl

theorem earlier_le (h : p ≤ r) : priorSpan w p ≤ priorSpan w r :=
  span_mono (Set.image_mono (fun _ g => lt_of_lt_of_le g h))

theorem closed (h : ∀ i, mono s (emitted w i)) (u : x ∈ priorSpan w p) :
    stripe F s t x ∈ priorSpan w p := by
  have a : priorSpan w p ≤ (priorSpan w p).comap (stripe F s t) := by
    apply span_le.mpr
    rintro _ ⟨j,g,rfl⟩
    obtain ⟨b,y⟩ := h j
    change stripe F s t (emitted w j) ∈ priorSpan w p
    rw [projected y]
    split
    · exact subset_span ⟨_,g,rfl⟩
    exact zero_mem _
  exact a u

theorem agrees (h : ∀ i, mono s (emitted w i))
    (hx : solid s b x) (hy : solid s t y)
    (v : x ∉ priorSpan w p) (m : Leads (priorSpan w p) x y) : b = t := by
  by_contra u
  obtain ⟨a,_,g⟩ := m
  apply v
  simpa only [map_sub,map_smul,projected hx,projected hy,ite_true,
    ite_eq_right (Ne.symm u),smul_zero,sub_zero] using closed (t:=b) h g

end NR15.Flag.Ordered.TF
