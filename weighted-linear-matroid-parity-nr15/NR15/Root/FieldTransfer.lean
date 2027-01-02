import NR15.Root.FieldMask

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

theorem Same.regular (d : Same K h B k S) (p : Live h S X) (r : Nonsingular K X) :
    Nonsingular B X :=
  fun _ u v => r _ u (d.symm.rad (d.live p) ⟨u,v⟩).2

theorem Yard.masked (a : Yard K h S) : Yard (mask K h) h S :=
  ⟨mask_alt a.form _,a.idem,a.all,a.arms,
    fun _ p r => a.fresh _ p (a.same.symm.regular p r)⟩

theorem Yard.stars (a : Yard K h S) :
    Stars (within S (mask K h)) (owner a.all a.idem) := by
  refine ⟨a.masked.form.pull _,fun i => Subtype.ext (a.idem i),?_,?_,?_⟩
  · intro i
    obtain ⟨j,u,v⟩ := a.arms i.val i.property
    exact ⟨⟨j,a.all i i.property _ u⟩,Subtype.ext u,fun t => v (congrArg Subtype.val t)⟩
  · intro i j t
    exact ite_eq_left (show h i.val = h j.val from congrArg Subtype.val t)
  intro X p m r
  exact a.masked.fresh _ ⟨sub_out _,choice_out a.all a.idem p,m.image _⟩ (nonsingular_out r)

theorem Yard.win (d : Yard K h T) (l : S ⊆ T) :
    Won (Realizes K h S f) g X ↔ Live h S X ∧ Hit K X f g := by
  refine ⟨Won.hit,?_⟩
  rintro ⟨m,t⟩
  obtain ⟨x,a,b⟩ := t.ray (d.flat ⟨m.1.trans l,m.2⟩)
  exact ⟨x,⟨m,a⟩,b⟩

theorem Yard.ambient (d : Yard K h S) (r : y ∈ Space K h S f) :
    Hollow.Unseen S f y := by
  constructor
  · intro i m
    rw [← axis_dot y]
    exact r _ fun X l u => by
      obtain ⟨x,p,w⟩ := u.ray (d.flat l)
      rw [axis_dot] at w
      exact w (p.rad.1 _ (fun t => m (l.1 t)))
  exact r _ fun X l u => by
    obtain ⟨x,p,w⟩ := u.ray (d.flat l)
    exact w p.orth

end NR15.Root.Fieldwork
