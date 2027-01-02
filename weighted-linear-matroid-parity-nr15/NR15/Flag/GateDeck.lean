import NR15.Flag.GateLeg

/-! Value-space interface for an ordered flag. A stored column may
be an invertible triangular combination of actual columns. No
cardinality filtration is required on the presented basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open NR53.Wedge.Recover NR15.Root.Tags
variable {D : Type} [DecidableEq D]
  {Q : H → Tagged F N D} {m : H} {T R : Set H}
  {w t : ℤ} {X Y : Channel F N} {B : Finset D}

def body (Q : H → Tagged F N D) (m : H) :=
  {x | ∃ B, B ≠ ∅ ∧ Value Q m B x}

structure Deck (Q : H → Tagged F N D) (T : Set H)
    (o : C → H) (stem : H → N) (v : C → N → F) : Prop where
  inside : ∀ i, o i ∈ T
  free : ∀ i, v i (stem (o i)) = 0
  full : ∀ k ∈ T, ∀ B y, Value Q k B y →
    response (coord F (stem k)) y ∈ Submodule.span F (v '' {i | o i = k})
  original : ∀ i, letter o stem v i ∈ Submodule.span F (body Q (o i))

namespace Deck
variable (d : Deck Q T o stem v)
include d

theorem cover [Fintype D]
    (a : Sound Q R stem) (sub : T ⊆ R) :
    Covers Q T o (letter o stem v) (fun _ => Fintype.card D) := by
  intro k m J y e
  by_cases q : J = ∅
  · subst J
    rw [a.blank _ (sub m) _ e]
    exact Submodule.subset_span (Or.inl ⟨by simp,rfl⟩)
  have z := a.safe _ (sub m) J q _ e
  have f := a.fixed _ (sub m) J _ e
  rw [← spoke_eq _ f z]

  apply (show Submodule.span F (v '' {i | o i = k}) ≤
    (Submodule.span F (component o (letter o stem v)
      (fun _ => Fintype.card D) k J.card)).comap (spoke F (stem k)) from ?_)
    (d.full _ m _ _ e)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,h,rfl⟩
  exact Submodule.subset_span (Or.inr
    ⟨i,h,Nat.cast_le.mpr (Finset.card_le_univ J),by rw [letter,show o i = k from h]⟩)

theorem generated {S : Type} {small : S → C} {large : J → C}
    (g : Heavy.Split o m small large) (h : m ∈ T) (e : Value Q m B Y) :
    response (coord F (stem m)) Y ∈ Submodule.span F (Set.range (v ∘ large)) := by
  apply Submodule.span_mono _ (d.full _ h _ _ e)
  rintro _ ⟨i,k,rfl⟩
  obtain ⟨j,w⟩ := (g.full i).resolve_left fun ⟨a,r⟩ =>
    g.small _ ((congrArg o r).trans k)
  exact ⟨j,congrArg v w⟩

end Deck
end NR15.Flag.Pf.Tag.Setting
