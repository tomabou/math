import NR15.Tier.StudyPublish
/-! No nonempty tight completion remains after final signed
annotation. This is the vacuum condition for all displayed stars. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset Module
open NR15.Flag.Ordered NR15.Root.Slots
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {T : Set H}
  {pay : D → ℤ} {own : H → Set D} {stem : H → N}
  {A : Wedge.Form F (N → F)} {d : Dual F (N → F)}
  {raw : Finset D → N → F}
  [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))
  (sound : Sound Q T stem) (acct : Account Q T pay own)

include child in
theorem cleared [Fintype H]
    (vacuum : ∀ {w b B x y}, Use Q T B w b x y → B ≠ ∅ → vac (A.C y) = 0) :
    Heavy.cleared A (owner seed) stem (vector seed v) := by
  intro a n
  have x : a.val.toList ≠ [] := by
    intro e
    exact n (Subtype.ext (by simpa using! e))
  have e : Submodule.span F (Deck.present Q T a.val.toList) ≤ LinearMap.ker
      ((vac.toLinearMap : Channel F N →ₗ[F] F).comp A.C) := by
    apply Submodule.span_le.mpr
    rintro y ⟨_,_,_,_,u,k⟩
    exact vacuum u (k x)
  exact e ((deck child).packed (choice_nodup a) (fun i _ => (deck child).inside i))

open NR53.Phys NR53.Front NR15.Digit

namespace Witness.Endpoint
variable [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} (e : b.Endpoint a)

theorem vacuum {w d : ℤ} {J : Selection t.pairs} {X Y : Channel F (Fin b.n)}
    (h : Use e.Q Set.univ J w d X Y) (n : J ≠ ∅) :
    vac ((matrixForm e.masked.form).C Y) = 0 := by
  have m := h.join
  rw [e.known.forgetful] at m
  have l := (m.bound (fun i _ => (e.d.stack.saved.shape paint_odd).real i)).1
  have r := (l.forget_side.contract e.d.stack.root.tariff.form).scalar.2
  by_contra z
  split at r
  · have q : NonsingularOn b.A (Drain.scope b.τ (tag t) J ∅) := by
      refine e.known.test (Z:=∅) (by simp) ⟨_,⟨_,_,h⟩,?_⟩
      rw [fixedAxes,toList_empty,Wedge.word,one_mul]
      rwa [← r]
    have u := b.positive n q
    have d : w = charge t x J := (h.priced e.known.account.price e.known.account.dis).2
    omega
  exact z r

end Witness.Endpoint
end NR15.Tier.Study
