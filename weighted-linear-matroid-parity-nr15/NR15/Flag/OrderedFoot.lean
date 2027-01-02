import NR15.Flag.OrderedCoord
import NR15.Flag.OrderedFrame

/-! Pulling back a heavy reading to the flattened star dictionary
gives exactly the designated leg coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier NR15.Root.Slots
variable [DecidableEq H] [Fintype ↥T] {U : ↥T → Type}
  [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  {K : Type} [LinearOrder K]
  {group : ∀ i,U i → Finset D} {seed : ∀ i,U i}
  {v : ∀ i,U i → N → F} {r : ∀ i,U i → ℕ}
  {key : (∀ i,U i) → K}

variable {m : ↥T} {i : Pick seed m} {a b : SideChoice seed m}

open Module
variable {A : Wedge.Form F (N → F)} {d : Dual F (N → F)} [Fintype H]
  (child : ∀ i, Box (Q i.val) (stem i.val) (seed i) (v i) (group i) (r i))

namespace TF
open NR15.Root
variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq F]
    {h : I → I} {tip : All seed → I} {L : I → N → F}
    {ρ : I → ℕ} {w : NR15.Root.Flag.Sequence I F}
    (a₀ : Atlas (owner seed) h tip stem (vector seed v) L)
    (paid : ∀ i, ρ (tip i) = priority seed r i)

variable {l : Legs A d (stem m.val) (lights seed m) stem (wings seed v m) (cores seed v m)}
    (c : Coordinate l)

include a₀ c in
theorem foot (i : Pick seed m) :
    TF.test (Wedge.extend L) (l.read i) = axis F (tip (big seed m i)) := by
  rw [Atlas.read]
  funext u
  obtain ⟨⟨k,y⟩,rfl|rfl⟩ := a₀.full u
  · rw [Function.comp_apply,a₀.vector]
    by_cases n : k = m
    · subst k
      change l.read i (cores seed v m y) = axis F _ (tip (big seed m y))
      by_cases h : y = i
      · subst y
        rw [l.self]
        simp [axis]
      have p : tip (big seed m y) ≠ tip (big seed m i) := by
        intro e
        have q := a₀.one e
        exact h (by simpa [big] using q)
      rw [l.other _ _ h]
      simp [axis,p]
    let t : Side seed m := ⟨⟨k,y⟩,n⟩
    have p : tip (small seed m t) ≠ tip (big seed m i) :=
      fun e => n (congrArg Sigma.fst (a₀.one e))
    change l.read i (wings seed v m t) = axis F _ (tip (small seed m t))
    rw [c.wing]
    simp [axis,p]
  rw [Function.comp_apply,a₀.base]
  have p := (a₀.diff (big seed m i) ⟨k,y⟩).symm
  have z : l.read i (axis F (stem (owner seed ⟨k,y⟩))) = 0 := by
    by_cases n : k = m
    · subst k
      exact c.hub i
    exact c.stem i ⟨⟨k,y⟩,n⟩
  rw [z]
  simp [axis,p]

include a₀ c in
theorem point (i : Pick seed m) (x : I → F) :
    l.read i (Wedge.extend L x) = x (tip (big seed m i)) := by
  rw [← pair,foot a₀ c,axis_dot]

end TF
end NR15.Flag.Ordered

