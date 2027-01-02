import NR53.ThinPile

/-! A popped slot refers to the corresponding child of the old node. A retained slot uses exactly its previous support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}

variable (b : ExactSize R h γ) (z : Peel R s p h P o)
include b

theorem ExactSize.release : ExactSize z.hubs z.pile γ := by
  intro k
  let a := R.ofAxis k.val
  let V := {i | R.ofAxis i = a}
  have u (i) (t : z.hubs.ofAxis i = k) : i ∈ V := by
    exact (z.belongs i).symm.trans (congrArg z.boss t)
  by_cases l : o a
  · have g := ((z.valid a).popped l).points
    have m : {i | z.hubs.ofAxis i = k} = childAt h V k.val := by
      ext i
      have e (w : i ∈ V) : (Pile.top (h i)).2.1 = (z.pin i).val := by
        rw [Peel.pin,show R.ofAxis i = a from w];exact g.head i w
      constructor
      · intro t
        have y := u i t
        exact ⟨y,(e y).trans (congrArg (fun v : z.Tops => v.val.val) t)⟩
      · rintro ⟨y,t⟩
        exact Subtype.ext (Fin.ext ((e y).symm.trans t))
    have v : (childAt h V k.val).Nonempty := ⟨k.val,m ▸ z.hubs.own k⟩
    have y := (b a).down v g.exists_at
    rw [← m] at y
    apply y.change
    intro i t
    have f : R.ofAxis i = a := u i t
    rw [Peel.pile,f,ite_eq_left l];exact Or.inl rfl
  · have e : {i | z.hubs.ofAxis i = k} = V := by
      ext i
      refine ⟨u i,fun t => ?_⟩
      have w := (Released.kept z (i:=i) (by rwa [show R.ofAxis i = a from t])).1
      have y := (Released.kept z (i:=k.val) l).1
      exact Subtype.ext (w.trans ((congrArg R.hub t).trans (y.symm.trans k.property)))
    rw [e]
    refine (b a).change ?_
    intro i t
    exact Or.inr (Released.kept z (by rwa [show R.ofAxis i = a from t])).2.2

end NR53.Phys
