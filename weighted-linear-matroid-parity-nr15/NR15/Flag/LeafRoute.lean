import NR15.Flag.LeafLayered
import NR53.ActivityChild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}


open NR53.Branched.Rescan.Period
theorem child_route (z : Peel R s p h P o) (i : Fin n)
    (v : RegionTrees 0 R h γ) 
    (a₀ : 0 < (z.pile i).2.1) (b : IndexStack.wide (z.pin i) {j | z.pin j = z.pin i})
    (d : agree γ {j | R.ofAxis j = R.ofAxis i} {j | z.pin j = z.pin i}) :
    linked γ (z.pin i) (Wedge.home R i) := by
  let a := R.ofAxis i
  let V := {j | R.ofAxis j = a}
  have u (j) (e : z.pin j = z.pin i) : j ∈ V := by
    exact (z.parent j).symm.trans ((congrArg R.ofAxis e).trans (z.parent i))
  by_cases l : o a
  · have g := ((z.valid a).popped l).points
    have m : {j | z.pin j = z.pin i} = childAt h V (z.pin i) := by
      ext j
      have e (w : j ∈ V) : (Pile.top (h j)).2.1 = (z.pin j).val := by
        rw [Peel.pin,show R.ofAxis j = a from w];exact g.head j w
      constructor
      · intro t
        have y := u j t
        exact ⟨y,(e y).trans (congrArg Fin.val t)⟩
      · rintro ⟨y,t⟩
        exact Fin.ext ((e y).symm.trans t)
    rw [m] at b d
    have i₀ : i ∈ childAt h V (z.pin i) := by rw [← m];exact rfl
    have z₀ := v a
    have t := z₀.down ⟨i,i₀⟩ g.exists_at
    have r := t.here
    have q : (0:Fin n → ℕ) (z.pin i) < (lower h (z.pin i)).2.1 := by
      rw [Peel.pile,ite_eq_left l] at a₀
      cases t with
      | flat _ _ e => exact (a₀.ne (e i i₀).symm).elim
      | more _ _ k => exact k _ r
    cases z₀ with
    | flat r _ e => exact ((g.exists_at _ r).ne (e _ r).symm).elim
    | more _ _ _ _ _ rule => exact rule _ r q b d
  exact .inl (Released.kept z (i:=i) l).1

theorem flat_kept (z : Peel R s p h P o) (i : Fin n)
    (e : (h i).2.1 = 0) : ¬o (R.ofAxis i) := by
  intro u
  have g := ((z.valid (R.ofAxis i)).popped u).points
  exact (g.exists_at i rfl).ne e.symm

end NR53.Phys.Bands
