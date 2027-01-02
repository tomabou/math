import NR15.Flag.OrderedDye

/-! Every failure output survives when the numerical scan uses at
most the expected number of slots. Completeness, saturation, and the
single residual slot force equality. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I V A : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]
  {h : I → I} {ρ : I → ℕ} {w : Sequence I F}
  {R : Menu I F} {rel : A → A → Prop} {raw : A → V}
  {embed : (I → F) →ₗ[F] V} {encode : A → Finset I}
  {x : Dual F V} {i j : Fin w.length}

open NR53.Skew NR15.Root
variable {p f : I → F} {K : Matrix I I F}
  (s : DNS.Spine.Stars K h)
  (a : Saturated K h f)
  (c : End univ f p)
  (n : Normal K h univ f ρ w)

def emitted (w : Sequence I F) (i : Fin w.length) := (w.get i).1

include s a c n in
theorem top : ⊤ ≤ span F (Set.range (extra p (emitted w))) := by
  intro y _
  by_contra u
  obtain ⟨φ,m,z⟩ := outside u
  let g := (dotProductEquiv F I).symm φ
  have pr (x) : g ⬝ᵥ x = φ x := by
    rw [← dotProductEquiv_apply_apply]
    simp [g]
  have l : Lost g w := by
    intro t e
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp e
    rw [pr]
    exact z _ (subset_span ⟨some j,rfl⟩)
  obtain ⟨r,k⟩ := a g (fun X u v => (n.complete s).mp l _ ⟨subset_univ _,u,v⟩)
  have j : g ⬝ᵥ p = 0 := (pr p).trans (z _ (subset_span ⟨none,rfl⟩))
  rw [k,smul_dotProduct,c.norm,smul_eq_mul,mul_one] at j
  apply m
  rw [← pr,k,j,zero_smul,zero_dotProduct]

include s a c n in
theorem free (b : w.length + 1 = Fintype.card I) : LinearIndependent F (emitted w) := by
  have t : LinearIndependent F (extra p (emitted w)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (top s a c n)
      (by rw [Fintype.card_option,Fintype.card_fin,finrank_pi,b])
  exact (linearIndependent_option.mp t).1

include s a c n in
theorem every (b : w.length + 1 = Fintype.card I)
    (u : Function.Injective embed) (i : Fin w.length) : i ∈ kept embed w := by
  have t : LinearIndependent F (read embed w) :=
    (free s a c n b).map' embed (LinearMap.ker_eq_bot.mpr u)
  intro z
  apply linearIndependent_iff_notMem_span.mp t i
  refine (before_le (v:=read embed w) (key:=id) (y:=i) ?_) z
  intro j m
  exact subset_span ⟨_,⟨Set.mem_univ _,ne_of_lt (show j < i from m)⟩,rfl⟩

end NR15.Flag.Ordered.TF
