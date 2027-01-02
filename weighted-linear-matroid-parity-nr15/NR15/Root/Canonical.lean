import NR15.Root.Determined
import NR53.OpenProof

/-! A single linear response per real support. Responses on sets
outside their assigned part are defined to be zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
variable {F I J L H U : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq L]
  {D : Family F I U} {R : Hubs D H} {T : Set H} {Q : H → Tagged F I L}
  {p s : I → ℤ} {P : H → FamilyOut F I} {pay : L → ℤ}
  {a b : ℤ} {x y : Channel F I} {S : Finset L}

def Value (Q : H → Tagged F I L) (k : H) (S : Finset L) (y : Channel F I) :=
  ∃ a b x, Q k S a b x y

theorem realizes (shape : Shape R p s P) (i : H) :
    Realizes p s (P i) (stars F (R.hub i) {j | R.ofAxis j = i}) := by
  rw [← leaves_set]
  exact shape.real i

theorem Real (e : (fun k => forget (Q k)) = P) {k : H}
    (v : Q k S a b x y) : P k a b x y := by
  rw [← e]
  exact ⟨S,v⟩

theorem focused (shape : Shape R p s P) {i : H} (q : P i a b x y) :
    focus (R.hub i) y = y := by
  apply focus_span _ {j | R.ofAxis j = i}
  rw [← (realizes shape i).span]
  exact Submodule.subset_span ⟨a,b,x,q⟩

structure Canonical (Q : H → Tagged F I L) (P : H → FamilyOut F I)
    (owner : L → ↥T) (raw : ↥T → Finset L → Channel F I) : Prop where
  source : (fun k => forget (Q k)) = P
  local_on : Local Q owner raw
  complete : ∀ i J y, Value Q i.val J y → raw i J = y
  blank : ∀ i, raw i ∅ = 1
  outside : ∀ i J, (∃ j ∈ J, owner j ≠ i) → raw i J = 0

variable {owner : L → ↥T} {raw : ↥T → Finset L → Channel F I}

theorem canonical (shape : Shape R p s P)
    (det : Determined Q T) (eq : (fun k => forget (Q k)) = P)
    (all : ∀ i J, (∀ j ∈ J, owner j = i) → ∃ y, Value Q i.val J y)
    (book : Account Q T pay (fun i => {j | (owner j).val = i})) :
    ∃ raw, Canonical Q P owner raw := by
  classical
  have uniq (i : ↥T) (J : Finset L) (y v : Channel F I)
      (t : Value Q i.val J y) (u : Value Q i.val J v) : y = v := by
    obtain ⟨a,b,x,r⟩ := t
    obtain ⟨a',b',x',w⟩ := u
    have xeq := det.one i.property r w
    have z := (book.price _ i.property r).2.trans (book.price _ i.property w).2.symm
    subst x' a'
    have key := ((shape.real _).bound (Real eq r)).1.forget_side.focus_unique
      ((shape.real _).bound (Real eq w)).1.forget_side (R.hub i.val)
    rwa [focused shape (Real eq r),focused shape (Real eq w)] at key
  let pick := fun (i : ↥T) (J : Finset L) =>
    if h : ∀ j ∈ J, owner j = i then (all i J h).choose else 0
  have loc : Local Q owner pick := by
    intro i J h
    rw [show pick i J = _ from dite_eq_left h]
    exact (all i J h).choose_spec
  have complete (i : ↥T) (J) (y) (t : Value Q i.val J y) : pick i J = y := by
    have g : ∀ j ∈ J, owner j = i := by
      obtain ⟨_,_,_,v⟩ := t
      exact fun _ z => Subtype.ext ((book.price _ i.property v).1 z)
    exact uniq i J _ _ (loc i J g) t
  refine ⟨pick,eq,loc,complete,fun i =>
    complete i ∅ 1 ⟨0,0,1,book.blank _ i.property⟩,?_⟩
  rintro i J ⟨j,hj,b⟩
  exact dite_eq_right (fun h => b (h _ hj))

namespace Canonical
variable (c : Canonical Q P owner raw)
include c

theorem span (shape : Shape R p s P) (i : ↥T) :
    Submodule.span F (Set.range (raw i)) = Submodule.span F (virtuals R i.val) := by
  rw [← (shape.real i.val).span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    by_cases h : ∀ j ∈ J, owner j = i
    · obtain ⟨a,b,x,u⟩ := c.local_on _ _ h
      exact Submodule.subset_span ⟨a,b,x,Real c.source u⟩
    push Not at h
    rw [c.outside i J h]
    exact Submodule.zero_mem _
  apply Submodule.span_mono
  rintro y ⟨a,b,x,u⟩
  rw [← c.source] at u
  obtain ⟨J,w⟩ := u
  exact ⟨J,c.complete i J y ⟨a,b,x,w⟩⟩

theorem form (shape : Shape R p s P) (i : ↥T) (J : Finset L) :
    focus (R.hub i.val) (raw i J) = raw i J := by
  apply focus_span _ {j | R.ofAxis j = i.val}
  rw [← leaves_set,← c.span shape i]
  exact Submodule.subset_span ⟨_,rfl⟩

end Canonical
end NR15.Root.Tags
