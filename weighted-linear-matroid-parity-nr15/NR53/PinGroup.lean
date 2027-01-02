import NR53.SlimGroups
import NR53.PinGuide

/-! Classify a new head by its previous parts. Nonbinary groups have a row and contain at least two ordinary tips. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Finset Matrix Classical
variable {F U I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {f : Alt B} {γ : I → Bool}

theorem Broad.has_mark (s : R.Broad k) (u : Slim R γ) :
    ∃ i, R.ofAxis i = k ∧ γ i = true := by
  by_contra! v
  obtain ⟨j,r,w,d⟩ := u.pair (k:=k) (fun i y => Bool.eq_false_iff.mpr (v i y))
  obtain ⟨a,b,f,h,l,m,t⟩ := s.two
  exact t ((d _ f l).trans (d _ h m).symm)

theorem one_tip (s : ¬R.Broad k) :
    ∃ i, R.ofAxis i = k ∧ i ≠ R.hub k ∧ ∀ j, R.ofAxis j = k → j ≠ R.hub k → j = i := by
  obtain ⟨u,e⟩ := R.exists_tip k
  have n : R.tip u ≠ R.hub k := e ▸ R.diff u
  exact ⟨R.tip u,e,n,fun j v t => by_contra fun d => s ⟨j,R.tip u,v,e,t,n,d⟩⟩

variable [Fintype U] {E : R.Resolution}
namespace Guide
variable {g : Guide E} {a : g.Heads}

theorem into : g.toHead i = a ↔ E.together (R.ofAxis a.val) (R.ofAxis i) := by
  rw [← g.group]
  apply Iff.trans (show g.toHead i = a ↔ g.stage.pin a.val = g.stage.pin i from by
    rw [a.property]
    exact ⟨fun e => (congrArg Subtype.val e).symm,fun p => Subtype.ext p.symm⟩)
  exact g.joined

theorem multi (l : E.together (R.ofAxis a.val) k) (ne : k ≠ R.ofAxis a.val) :
    (g.clusters B c f).Broad a := by
  obtain ⟨u,t⟩ := R.exists_tip k
  have p : g.toHead (R.hub k) = a := into.mpr (by rw [R.own]; exact l)
  have y : R.ofAxis (R.tip u) = k := t
  have r : g.toHead (R.tip u) = a := into.mpr (by rw [y]; exact l)
  refine ⟨R.hub k,R.tip u,p,r,?_,?_,?_⟩
  · intro e
    exact ne ((R.own k).symm.trans (congrArg R.ofAxis e))
  · intro e
    exact ne (y.symm.trans (congrArg R.ofAxis e))
  exact Ne.symm (t ▸ R.diff u)

theorem alone (s : ¬(g.clusters B c f).Broad a) :
    ∀ k, E.together (R.ofAxis a.val) k → k = R.ofAxis a.val :=
  fun _ l => by_contra fun n => s (multi l n)

theorem at_head (w : E.full (R.ofAxis a.val)) : g.pin (R.ofAxis a.val) = a.val := by
  have e := a.property
  change g.who a.val = a.val at e
  rwa [who,ite_eq_left w,point] at e

end Guide
end NR53.Skew.Hubs
