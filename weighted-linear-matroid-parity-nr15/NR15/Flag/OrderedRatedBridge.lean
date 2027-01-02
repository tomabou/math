import NR15.Flag.OrderedRatedFrame

/-! Lift the solver's block order to the product tuple. -/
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


variable {π : ↥T → ℕ} {ι : I → ℕ}
  (pi : Function.Injective π) (id : ∀ i, ι (tip i) = π i.1)
  (hub : ∀ i, ι (h (tip i)) = π i.1)

include child a₀ paid pi id hub

theorem ranked_trace
    (stars : DNS.Spine.Stars (A.table L) h)
    (g : NR15.Root.Flag.Highest h ρ ι (NR15.Root.Flag.Realizes (A.table L) h univ (d ∘ L)) w)
    {src : Fin w.length → ∀ i,U i}
    (z : ∀ i, pins h tip (select seed (src i)) = (w.get i).2) :
    Trace F (Wins π r) (sheet A d stem seed v) (fun i : Index (Wedge.extend L) w => src i.val)
      (cols (Wedge.extend L) w) (rank (Wedge.extend L) w) :=
  (guided child a₀ paid stars).rated g (improved child a₀ paid pi id hub) (fun i => z _)

end TF
end NR15.Flag.Ordered
