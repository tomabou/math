import NR53.TightUnique
import NR53.GateBlock

/-! Root price accounting. The two testing rows are themselves
priced. Both can be supported on the dummy axes, at price zero. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ}
  {B Z : Form F (I → F)} {c z : I → F}
  {w b u d : ℤ} {x y : Ext F (I → F)}

def TestRow (p s : I → ℤ) (u d : ℤ) (c : I → F) :=
  ∀ i, c i ≠ 0 → u + p i = 0 ∧ d + s i = 0

theorem TestRow.priced (a : TestRow p s u d c) :
    Priced p s u d (dotProductEquiv F I c) (dotProductEquiv F I c) := by
  refine ⟨fun i h => ?_,fun i => ?_⟩
  · rw [dotProductEquiv_apply_apply,dot_axis] at h
    exact ⟨(a i h).1.ge,(a i h).2⟩
  · rw [dotProductEquiv_apply_apply,dot_axis]
    by_cases h : c i = 0
    · simp [h]
    · rw [ite_eq_left (a i h).1]

def tested (B : Form F (I → F)) (c z : I → F) : Ext F (I → F) →ₗ[F] F :=
  (dotProductEquiv F I z).comp ((response (dotProductEquiv F I c)).comp B.C)

theorem tested_eq : tested B c z x =
    vac (cut (dotProductEquiv F I z) (cut (dotProductEquiv F I c) (B.C x))) := by
  exact eval_first (dotProductEquiv F I z) (cut (dotProductEquiv F I c) (B.C x))

theorem Exposure.tested {v e : ℤ} (h : Exposure p s w b x y)
    (a : Compatible p s B Z) (r : TestRow p s u d c) (t : TestRow p s v e z) :
    (Wedge.tested B c z x ≠ 0 → 0 ≤ v+(u+w) ∧ e+(d+b) = 0) ∧
    Wedge.tested Z c z y = if v+(u+w) = 0 then Wedge.tested B c z x else 0 := by
  simp only [tested_eq]
  exact (((h.contract a).cut_pair r.priced).cut_pair t.priced).scalar

theorem Exposure.exact_test {v e : ℤ} (h : Exposure p s w b x y)
    (a : Compatible p s B Z) (r : TestRow p s u d c) (t : TestRow p s v e z) :
    Wedge.tested Z c z y ≠ 0 ↔ Wedge.tested B c z x ≠ 0 ∧ v+(u+w) = 0 := by
  rw [(h.tested a r t).2]; split <;> simp [*]

/-! P.5, P.9, W.5. The root test over virtual candidates is
equivalent to a nonzero coefficient at exactly zero price. -/
section

omit [Fintype I] [DecidableEq I] in
theorem span_detect {E : Type} [AddCommGroup E] [Module F E] {A Y : Set E}
    (h : Submodule.span F A = Submodule.span F Y) (f : E →ₗ[F] F) :
    (∃ x ∈ A, f x ≠ 0) ↔ ∃ y ∈ Y, f y ≠ 0 := by
  have t (S : Set E) : ¬(∃ a ∈ S, f a ≠ 0) ↔ Submodule.span F S ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    simp [Set.subset_def]
  exact not_iff_not.mp (by rw [t,h,t])

variable [Fintype U] {P : H → FamilyOut F I}

theorem virtual_root (R : Hubs D H) (z : I → F) :
    (∃ T, R.success z T) ↔ ∃ x, Mix (virtuals R) Set.univ x ∧
      tested (matrixForm D.form) D.c z x ≠ 0 := by
  have h := virtual_query R D.c z Set.univ univ (by simp)
  simp only [subset_univ,true_and] at h
  exact h

theorem root_test {v e : ℤ}
    (a : Compatible p s B (matrixForm D.form))
    (r : TestRow p s u d D.c) (t : TestRow p s v e z)
    (h : ∀ k, Realizes p s (P k) (virtuals R k)) :
    (∃ T, R.success z T) ↔ ∃ w b x y, Join P Set.univ w b x y ∧
      tested B D.c z x ≠ 0 ∧ v+(u+w) = 0 := by
  have f : Submodule.span F (tightSet (Join P Set.univ)) = blends F (virtuals R) Set.univ := by
    rw [join_span]
    exact swap_parts (fun k _ => (h k).span)
  refine (virtual_root R z).trans ((span_detect f (tested (matrixForm D.form) D.c z)).symm.trans ?_)
  constructor
  · rintro ⟨y,⟨w,b,x,g⟩,l⟩
    exact ⟨w,b,x,y,g,((g.bound (fun k _ => h k)).1.exact_test a r t).mp l⟩
  · rintro ⟨w,b,x,y,g,l⟩
    exact ⟨y,⟨w,b,x,g⟩,((g.bound (fun k _ => h k)).1.exact_test a r t).mpr l⟩

end

end NR53.Wedge
