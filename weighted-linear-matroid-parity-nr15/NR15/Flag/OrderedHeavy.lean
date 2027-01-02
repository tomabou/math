import NR15.Flag.OrderedPick
import NR15.Flag.OrderedAmount

/-! The exact hypothesis on the transfer procedure for a heavy child.
Priority of the heavy arm need only hold at principal positions.
Auxiliary terms may be interleaved arbitrarily. -/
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

variable {src : Index (Wedge.extend L) w → ∀ i,U i}
  (stars : DNS.Spine.Stars (A.table L) h)
  (normal : NR15.Root.Flag.Normal (A.table L) h univ (d ∘ L) ρ w)
  (sm : ∀ i, pins h tip (select seed (src i)) = (w.get i.val).2)
  (tr : Trace F (Weak r) (sheet A d stem seed v) src
    (cols (Wedge.extend L) w) (rank (Wedge.extend L) w))
  {s : N → ℤ} {E G : Set N} {paint : Pick seed m → ℤ}
  (g : Certified l s E G paint)

local notation "Z" => Index (Wedge.extend L) w
local notation "X" => cols (Wedge.extend L) w
local notation "R₁" => rank (Wedge.extend L) w

variable {heavy : I → Prop}
  (heads : ∀ i, heavy (tip (big seed m i)))
  (prior : Priority (A.table L) h (d ∘ L) ρ w heavy)


include a₀ c paid stars heads prior in
theorem silent_arms {u : Z} (i : Pick seed m) (a : l.read i (X u) ≠ 0)
    (z : Quiet X R₁ u (l.read i))
    (e : Dual F (N → F)) (p : Quiet X R₁ u e) (y : e (X u) ≠ 0)
    (j : Pick seed m) (lt : position seed r m j < position seed r m i)
    (b : SideChoice seed m) :
    e (sheet A d stem seed v (slot seed m j b)) = 0 := by
  have t := first z
  rw [foot a₀ c] at t
  have z' : (w.get u.val).1 (tip (big seed m i)) ≠ 0 := by
    rw [← point a₀ c i (w.get u.val).1]
    exact a
  have r' : ρ (tip (big seed m i)) < ρ (tip (big seed m j)) := by
    rw [paid,paid]
    exact prior_iff.mp lt
  have f := prior _ _ _ (TF.split u.val) _ (heads i) t z' _ (first p)
    (by rw [pair]; exact y) _ (heads j) r'
  by_contra n
  have hit := (a₀.wins (d:=d) (x:=e) stars (select seed (slot seed m j b))).mpr n
  apply f _ hit.hit.1.2.1 _ hit.hit.2
  exact (a₀.selected _).mpr ((mem_select _ _ _).mpr (slot_at _ _).symm)

include child a₀ c paid stars heads prior normal sm tr g in
theorem focus :
    ∃ (pos : Pick seed m → Z) (side : Pick seed m → SideChoice seed m),
      Focused l (position seed r m) (sheet A d stem seed v) (slot seed m)
        (Weak r) src X R₁ pos side := by
  choose pos own prev using live_leg child tr g
  choose side slot' using fun i => picked a₀ c normal sm i (own i) (prev i)
  refine ⟨pos,side,tr,(ribbon child A d m).read,?_,slot',own,prev,?_⟩
  · intro i j h
    have e := congrArg (fun x => x m) (((slot' i).symm.trans
      (congrArg src h)).trans (slot' j))
    rw [slot_at,slot_at] at e
    exact Subtype.ext e
  exact fun i => silent_arms a₀ paid c stars heads prior i (own i) (prev i)


end TF
end NR15.Flag.Ordered
