import NR15.Flag.OrderedTable

/-! Stored nonunit arms can be taken exactly from the sheared sequence
of corrected local columns. -/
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

open NR15.Tier Submodule
variable {I K : Type} [DecidableEq I] [LinearOrder K]
  {blank i : I} {v : I → N → F} {label : I → Finset D} {rank : I → ℕ}

variable {c : I → Channel F N} {key : I → K}
  {L : (N → F) →ₗ[F] (N → F)} {x : I → N → F}

namespace Raw
variable (h : Raw j blank c v L key)
include h

theorem accurate (t : Leads (before F v key i) (v i) (x i)) :
    L (x i) j = 0 := by
  let P := LinearMap.ker ((coord F j).comp L)
  have p : before F v key i ≤ P := before_le (fun k _ => h.free k)
  exact (t.eq p).mp (h.free i)

theorem read_display (t : ∀ i ∈ greedy F v key,
      Leads (before F v key i) (v i) (x i)) (m : i ∈ greedy F c key) :
    response (coord F j) (display j L blank x i) =
      if i = blank then 0 else L (x i) := by
  rw [display]
  split
  · simp [response]
  next d =>
    exact spoke_read _ _ (h.accurate (t _ ((h.itself _ d).mp m)))

end Raw
end NR15.Flag.Ordered
