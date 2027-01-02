import NR15.Tier.SxCore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

def Free (R : Hubs D H) (color : I → Bool) (h : I) (f : I → F) (i j : I) :=
  ∃ a b, (a ≠ 0 ∨ b ≠ 0) ∧ Quiet R color h f i j a b

structure Outer (R : Hubs D H) (color : I → Bool) (h i j : I) : Prop extends Twin R i j where
  fst : color i = false
  snd : color j = false
  other : ¬ InCore R h i

theorem Outer.far (t : Outer R color h i j) : i ≠ h ∧ j ≠ h :=
  ⟨fun e => t.other (congrArg _ e),fun e => t.other (t.right.symm.trans (congrArg _ e))⟩

theorem Held.joins (u : Held g color h f) (t : Outer R color h i j) :
    g.point i ≠ h ↔ Free R color h f i j := by
  constructor
  · intro m
    by_cases v : E.full (R.ofAxis i)
    · exact ⟨_,_,.inr one_ne_zero,(u.quiet t.fst t.snd).mpr <|
        t.solo_hush u.visible u.prefer (u.solo _ (by rw [u.pin];exact m)) v⟩
    exact ⟨1,0,.inl one_ne_zero,(u.quiet t.fst t.snd).mpr (first_silent.mpr
      ((soundless_pivot t.toTwin u.visible).mpr v))⟩
  rintro ⟨a,b,z,c⟩ m
  have v : E.full (R.ofAxis i) := (E.same (g.group.mp (m.trans u.pin.symm))).mpr u.live
  have q : g.point j = h := (congrArg g.pin t.right).trans m
  have w : Hush g i j a b := (u.quiet t.fst t.snd).mp c
  have r := t.hush w (k:=i) (by rw [Guide.active,ite_eq_left v,m];exact t.far.1)
  have s := t.hush w (k:=j)
    (by rw [Guide.active,t.right,ite_eq_left v,q];exact t.far.2)
  rw [g.lead] at r s
  have e : g.vec i j = 0 := by
    simp [Guide.vec,m,axis,t.far.2,t.diff.symm]
  have l : g.vec j i = 0 := by
    simp [Guide.vec,q,axis,t.far.1,t.diff]
  rw [e,mul_zero,mul_one,zero_sub,neg_eq_zero] at r
  rw [l,mul_zero,mul_one,sub_zero] at s
  exact z.elim (· s) (· r)

theorem Held.full (u : Held g color h f) (t : Outer R color h i j) :
    E.full (R.ofAxis i) ↔ ¬Quiet R color h f i j 1 0 := by
  rw [u.quiet t.fst t.snd,first_silent,soundless_pivot t.toTwin u.visible,not_not]

theorem Held.frozen (u : Held g color h f) (t : Outer R color h i j) :
    E.dark (R.ofAxis i) ↔ Quiet R color h f i j 1 0 ∧ Quiet R color h f i j 0 1 := by
  rw [u.quiet t.fst t.snd,u.quiet t.fst t.snd,first_silent,last_silent,t.silent]

end NR15.Petal
