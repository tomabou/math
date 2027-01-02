import NR15.Tier.SxBasis
import NR53.Continue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}


def Hush (g : Guide E) (i j : I) (a b : F) :=
  a * D.c i + b * D.c j = 0 ∧
  ∀ k, g.active k → a * (D.B *ᵥ g.vec k) i + b * (D.B *ᵥ g.vec k) j = 0

theorem Twin.hush (t : Twin R i j) (m : Hush g i j a b) (u : g.active k) :
    a * g.vec k j - b * g.vec k i = 0 :=
  t.test g m.1 m.2 (g.member u)

def Soundless (g : Guide E) (i : I) :=
  D.c i = 0 ∧ ∀ k, g.active k → (D.B *ᵥ g.vec k) i = 0

theorem first_silent : Hush g i j 1 0 ↔ Soundless g i := by simp [Hush,Soundless]
theorem last_silent : Hush g i j 0 1 ↔ Soundless g j := by simp [Hush,Soundless]

theorem soundless_pivot (t : Twin R i j) (p : E.Visible) :
    Soundless g i ↔ ¬ E.full (R.ofAxis i) := by
  constructor
  · intro h
    apply p
    · rw [t.left,h.1]
    rw [t.left,R.blocks_iff]
    exact fun _ e => active_test g e h.2
  intro h
  have q : D.c (R.hub (R.ofAxis i)) = 0 := by
    by_cases w : E.dark (R.ofAxis i)
    · rw [t.left,E.initial _ w]
    have b := E.source _ (E.pivot_member h w)
    rwa [dot_axis] at b
  rw [t.left] at q
  refine ⟨q,fun k u => ?_⟩
  have z := E.pivot h _ (g.member u)
  rwa [t.left] at z

theorem Twin.silent (t : Twin R i j) :
    E.dark (R.ofAxis i) ↔ Soundless g i ∧ Soundless g j := by
  constructor
  · intro y
    have m (k) (h : E.dark (R.ofAxis k)) : Soundless g k :=
      ⟨E.initial _ h,fun _ u => E.silent _ h _ (g.member u)⟩
    exact ⟨m _ y,m _ (by rw [t.right];exact y)⟩
  rintro ⟨u,v⟩
  by_contra p
  have q (k) (m : g.active k) : g.vec k i = 0 ∧ g.vec k j = 0 := by
    have d := t.hush (first_silent.mpr u) m
    have e := t.hush (last_silent.mpr v) m
    simp only [one_mul,zero_mul,sub_zero,zero_sub,neg_eq_zero] at d e
    exact ⟨e,d⟩
  by_cases h : E.full (R.ofAxis i)
  · by_cases f : i = g.point i
    · have a : g.active j := by
        rw [Guide.active,t.right,ite_eq_left h,Guide.point,t.right,show g.pin (R.ofAxis i) = i from f.symm]
        exact t.diff.symm
      exact one_ne_zero ((g.lead j).symm.trans (q _ a).2)
    exact one_ne_zero ((g.lead i).symm.trans (q _ (by rw [Guide.active,ite_eq_left h];exact f)).1)
  exact one_ne_zero ((g.lead i).symm.trans
    (q _ (by rw [Guide.active,ite_eq_right h];exact ⟨p,t.left.symm⟩)).1)

end NR15.Petal
