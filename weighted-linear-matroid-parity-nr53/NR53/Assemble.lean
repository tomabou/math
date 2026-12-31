import NR53.ExposedFamily

/-! P.5 assembly theorem. The full map uses all contacts and the
accumulated pivot change. Only equality contacts and the original
row of the full component enter the virtual response calculation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

variable {p s : I → ℤ} {P : H → FamilyOut F I} {S : Set H}
  {B Z : Form F (I → F)} {j : I} {W : Set I} {Y : FamilyOut F I}

omit [Fintype I] in
theorem Realizes.corrected (u : Realizes p s Y (stars F j W)) (a : Compatible p s B Z) :
    Realizes p s (transfer Y B.C Z.C) (stars F j W) := by
  refine ⟨⟨_,_,u.empty,B.one,Z.one⟩,?_,?_⟩
  · rintro w b _ _ ⟨x,y,m,rfl,rfl⟩
    have d := u.bound m
    exact ⟨d.1.contract a,d.2⟩
  · rw [transfer_set,correct_span _ _ _ _ u.span]

variable [Fintype U] {E : R.Resolution} {k : H} {a : ℤ} {f : I → F}

def parent (E : R.Resolution) (k : H) (j : I) (f : I → F) (B : Form F (I → F))
    (P : H → FamilyOut F I) : FamilyOut F I :=
  transfer (Join P {h | E.together k h}) ((push (rebase j f)).toLinearMap.comp B.C)
    (branch R j (E.row k))

theorem assemble (c : E.full k) (v : E.row k j ≠ 0)
    (q : ∀ i, f i ≠ 0 → p j ≤ p i ∧ s j = s i)
    (r : ∀ i, E.row k i = if p j = p i then f i else 0)
    (g : ∀ i, s i % 2 = 1) (l : 0 < a)
    (h : Compatible p s B (matrixForm D.form))
    (u : ∀ t, E.together k t → Realizes p s (P t) (virtuals R t)) :
    Realizes (stretch p j a) s (parent E k j f B P)
      (stars F j {i | E.together k (R.ofAxis i)}) := by
  refine ⟨⟨_,_,.empty _,?_,branch_one _ _ _⟩,?_,?_⟩
  · rw [LinearMap.comp_apply,B.one,AlgHom.toLinearMap_apply,map_one]
  · rintro w b _ _ ⟨x,y,m,rfl,rfl⟩
    obtain ⟨z,d⟩ := m.bound u
    exact ⟨((z.contract h).rebase_at q r).stretch_part g d j l,d⟩
  · rw [parent,transfer_set,← Submodule.map_span,join_span]
    exact branch_span c v _ (fun t a => (u t a).span)

theorem form_branch (c : E.full k) (v : E.row k j ≠ 0)
    (g : ∀ i, s i % 2 = 1) (l : 0 < a)
    (h : Compatible p s B (matrixForm D.form))
    (d : ∃ q : ℤ × ℤ, ∀ i, D.c i ≠ 0 → (p i,s i) = q)
    (u : ∀ t, E.together k t → Realizes p s (P t) (virtuals R t)) :
    Realizes (stretch p j a) s (parent E k j (E.row k) B P)
      (stars F j {i | E.together k (R.ofAxis i)}) := by
  obtain ⟨q,d⟩ := d
  have m (i) (r : E.row k i ≠ 0) :
      p j = p i ∧ s j = s i := Prod.mk.inj (E.one_grade h.grade neg_neg d c v r)
  refine assemble c v (fun i r => ⟨(m i r).1.le,(m i r).2⟩) ?_ g l h u
  intro i
  by_cases y : E.row k i = 0
  · simp [y]
  · rw [ite_eq_left (m i y).1]

end NR53.Wedge
