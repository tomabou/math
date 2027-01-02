import NR15.Tier.BookTop

/-! Flatten all child books sharing one parent into one list of
candidate pairs. The empty choice is provided separately at no cost. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR53.Skew.Hubs NR15.Root.Tags
open Finset Submodule
variable {F I C L H : Type} [Field F] [DecidableEq I] [DecidableEq L]
  {o : C → H} {stem : H → I} {v : C → I → F} {label : C → Finset L}
  {Q : H → Tagged F I L} {T S : Set H} {k : H}
  {P : H → FamilyOut F I} {J : Finset L} {y : Channel F I}
  {pay : L → ℤ} {own : H → Set L}

structure Sound (Q : H → Tagged F I L) (T : Set H) (stem : H → I) : Prop where
  fixed : ∀ k ∈ T, ∀ J y, Value Q k J y → focus (stem k) y = y
  safe : Safe Q T
  blank : ∀ k ∈ T, ∀ y, Value Q k ∅ y → y = 1

theorem sound [Fintype I] {U : Type} {D : Family F I U} {R : Hubs D H} {p s : I → ℤ}
    (shape : Shape R p s P) (det : Determined Q T)
    (eq : (fun i => forget (Q i)) = P) (book : Account Q T pay own)
    (safe : Safe Q T) : Sound Q T R.hub := by
  refine ⟨?_,safe,?_⟩
  · rintro i _ _ _ ⟨a,b,x,q⟩
    exact focused shape (Real eq q)
  rintro i m y ⟨a,b,x,q⟩
  have blank := book.blank i m
  have e := det.one m q blank
  have f := (book.price i m q).2.trans (book.price i m blank).2.symm
  subst x a
  have u := ((shape.real i).bound (Real eq q)).1.forget_side.focus_unique
    ((shape.real i).bound (Real eq blank)).1.forget_side (R.hub i)
  rwa [focused shape (Real eq q),focus_empty] at u

abbrev Fiber (o : C → H) (k : H) := {i // o i = k}

def letter (o : C → H) (stem : H → I) (v : C → I → F) :=
  fun i => spoke F (stem (o i)) (v i)

structure Children (Q : H → Tagged F I L) (T : Set H) (o : C → H)
    (stem : H → I) (v : C → I → F) (label : C → Finset L) : Prop where
  inside : ∀ i, o i ∈ T
  table : ∀ k ∈ T, Book (Q k) (stem k) (fun i : Fiber o k => v i.val)
    (fun i : Fiber o k => label i.val)

namespace Children
variable (g : Children Q T o stem v label)
include g

omit [DecidableEq L] in
theorem genuine (i : C) : ∃ u : F, u ≠ 0 ∧
    Value Q (o i) (label i) (u • letter o stem v i) :=
  (g.table _ (g.inside i)).cert ⟨i,rfl⟩

omit [DecidableEq L] in
theorem nonempty (i : C) : label i ≠ ∅ :=
  (g.table _ (g.inside i)).nonempty ⟨i,rfl⟩

omit [DecidableEq L] in
theorem emits (a : Account Q S pay own) (sub : T ⊆ S) :
    Emits Q T o (letter o stem v) (labelCost label) label := by
  refine ⟨g.inside,fun _ => rfl,?_,g.genuine⟩
  intro i j ne
  obtain ⟨_,_,_,_,_,x⟩ := g.genuine i
  obtain ⟨_,_,_,_,_,y⟩ := g.genuine j
  have u := sub (g.inside i)
  have w := sub (g.inside j)
  exact Finset.disjoint_left.mpr fun _ e t =>
    Set.disjoint_left.mp (a.dis u w ne) ((a.price _ u x).1 e) ((a.price _ w y).1 t)

theorem covers (a : Sound Q S stem) (sub : T ⊆ S) :
    Covers Q T o (letter o stem v) (labelCost label) := by
  intro k m J y e
  by_cases q : J = ∅
  · subst J
    rw [a.blank _ (sub m) _ e]
    exact subset_span (Or.inl ⟨by simp,rfl⟩)
  have z := a.safe _ (sub m) J q _ e
  have f := a.fixed _ (sub m) J _ e
  obtain ⟨w,b,x,t⟩ := e
  have h := (g.table k m).spoke_above t z f
  refine (span_mono ?_) h
  rintro _ ⟨i,u,rfl⟩
  refine Or.inr ⟨i.val,i.property,u,?_⟩
  simp [letter,i.property]

end Children
end NR15.Tier.Tree
