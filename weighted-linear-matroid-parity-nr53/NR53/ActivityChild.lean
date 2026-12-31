import NR53.BandsPath
import NR53.BandsOpen

/-! The released child actually used by a cold group is a node of the recorded tree, including a possible unary step. -/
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

theorem child_seen (z : Peel R s p h P o) (i : Fin n) :
    Seen h {j | R.ofAxis j = R.ofAxis i} (Wedge.home R i) {j | z.pin j = z.pin i} (z.pin i) := by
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
    have y : (childAt h V (z.pin i)).Nonempty := ⟨i,by rw [← m];exact rfl⟩
    rw [m]
    exact .child g.exists_at y .self
  · have w : z.pin i = Wedge.home R i := (Released.kept z (i:=i) l).1
    have m : {j | z.pin j = z.pin i} = V := by
      ext j
      refine ⟨u j,fun t => ?_⟩
      have y := (Released.kept z (i:=j) (by rwa [show R.ofAxis j = a from t])).1
      exact y.trans ((congrArg R.hub t).trans w.symm)
    rw [m,w];exact .self

theorem three_wide {Y : Finset (Fin n)} (g : 3 ≤ #Y) (k : Fin n) :
    IndexStack.wide k (↑Y) := by
  have q : 1 < #(Y.erase k) := by
    by_cases y : k ∈ Y
    · have := card_erase_add_one y;omega
    · rw [erase_eq_of_notMem y];omega
  obtain ⟨i,u,j,v,e⟩ := one_lt_card.mp q
  exact ⟨i,j,(mem_erase.mp u).2,(mem_erase.mp v).2,(mem_erase.mp u).1,(mem_erase.mp v).1,e⟩

end NR53.Phys.Bands
