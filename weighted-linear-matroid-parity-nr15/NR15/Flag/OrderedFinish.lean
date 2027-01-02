import NR15.Flag.OrderedPayout
import NR15.Flag.OrderedHeavy

/-! If an actual successful principal position finishes the arm,
the last-response condition for a valuation run follows without
restrictions on the other columns. -/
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

local notation "B₁" => position seed r m
local notation "Trial" => sheet A d stem seed v
variable {pos : Pick seed m → Index (Wedge.extend L) w} {ss : Pick seed m → SideChoice seed m}
    (q : Focused l (position seed r m) (sheet A d stem seed v) (slot seed m) (Weak r) src
      (cols (Wedge.extend L) w) (rank (Wedge.extend L) w) pos ss)

def Finishes (K : Matrix I I F) (h : I → I) (f : I → F)
    (w : NR15.Root.Flag.Sequence I F) (i : I) :=
  ∀ P v D, w = P ++ v :: D → NR15.Root.Flag.Lost (axis F i) P → v.1 i ≠ 0 →
    ∀ e, NR15.Root.Flag.Lost e P → e ⬝ᵥ v.1 = 0 →
      ∀ S, Path.Choice h id S → i ∈ S → ¬ NR15.Root.Flag.Hit K S f e

include a₀ c stars q in
theorem settles (i : Pick seed m)
    (f : Finishes (A.table L) h (d ∘ L) w (tip (big seed m i))) :
    Settles l X R₁ pos i := by
  have t := first (show Quiet X R₁ (pos i) (l.read i) from q.prev i)
  rw [foot a₀ c] at t
  have z' : (w.get (pos i).val).1 (tip (big seed m i)) ≠ 0 := by
    rw [← point a₀ c i (w.get (pos i).val).1]
    exact q.own _
  intro e u b a
  have g := f _ _ _ (TF.split (pos i).val) t z' _ (first u) (by rw [pair]; exact b)
  by_contra n
  have p := (a₀.wins (d:=d) (x:=e) stars (select seed (slot seed m i a))).mpr
    (show e (Trial (slot seed m i a)) ≠ 0 by rw [q.read]; exact n)
  apply g _ p.hit.1.2.1 _ p.hit.2
  exact (a₀.selected _).mpr ((mem_select _ _ _).mpr (slot_at _ _).symm)

end TF
end NR15.Flag.Ordered

