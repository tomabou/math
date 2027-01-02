import NR15.Flag.OrderedHit
import NR15.Flag.OrderedFoot

/-! Each first nonzero leg position is retained even after
dependent rows are discarded. Its winning support selects that
same leg, with one arbitrary admissible side choice. -/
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


include child g tr in
theorem live_leg (i : Pick seed m) :
    ∃ u, l.read i (X u) ≠ 0 ∧ Quiet X R₁ u (l.read i) := by
  obtain ⟨b,q⟩ := g.safe.possible
  apply tr.first_hit _ (u:=slot seed m i b)
  rw [(ribbon child A d m).read,l.projection,l.self,mul_one]
  exact q

include a₀ c normal sm in
theorem picked {u : Z} (i : Pick seed m) (a : l.read i (X u) ≠ 0)
    (z : Quiet X R₁ u (l.read i)) :
    ∃ b, src u = slot seed m i b := by
  have k := normal.found _ _ _ (TF.split u.val) (TF.test (Wedge.extend L) (l.read i))
    (first z) (by rw [pair]; exact a)
  rw [foot a₀ c,← sm] at k
  obtain ⟨y,⟨_,b⟩,e⟩ := k
  rw [axis_dot] at e
  have m' := (a₀.selected (a:=select seed (src u)) (big seed m i)).mp
    (by_contradiction fun t => e (b.rad.1 _ t))
  have p : i.val = src u m := (mem_select _ _ _).mp m'
  obtain ⟨j,b',r⟩ := locate (src u) (m:=m) (seed:=seed)
    (fun t => i.prop (p.trans t))
  rw [r,slot_at] at p
  exact ⟨b',by rw [r,Subtype.ext p]⟩


end TF
end NR15.Flag.Ordered
