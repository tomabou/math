import FastLDMI.Blocking.Pipe.Tree.Reform

/-! The selected-site rule is deterministic and produces exactly the surveyed residue required for restarting the tree. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Patch
variable {f : Fin m → Fin N} {u₀ : Square m K} {xs : List (Physical.Stroke N K)}
  {w₀ : Flags N} {z₀ : Physical N K} {b₀ : Physical.Packet K N}

open Arms.Restore
variable {g : Fin N → Fin N} {X : Arms.Site (Fin N) K} {p₀ : Fin N → K}
  {axis : Axis (Fin N)} {G₀ : Sq K N}

variable (a₀ : Permit θ N q C) (b : Given g A B X P z₀ b₀)
include a₀ b

theorem prepared :
    Arms.Agree (corrected A b₀) (replenish θ B X P b₀).value.1 X.zone ∧
    Alt (replenish θ B X P b₀).value.1 ∧
    Arms.Clean g (replenish θ B X P b₀).value.1 (X.zone \ P) := by
  have e := b.used.packet.nonempty.mono b.used.packet.sub
  have r := agrees a₀ e b.rep b.update b.ident b.saved
  have y := alternating a₀ e b.after.alt b.alt r
  exact ⟨r,y,b.after.congr y (r.sub sdiff_subset)⟩

theorem opens (axis : Axis (Fin N)) :
    ∃ R n, regrouping axis g θ B X P b₀ R n := by
  obtain ⟨_,_,z⟩ := regroup axis (replenish θ B X P b₀).value.2 (prepared a₀ b).2.2
  exact ⟨_,_,_,z,rfl⟩

theorem surveyed (v : regrouping axis g θ B X P b₀ R n) :
    Surveyed g (corrected A b₀) P X (Restore.wire A X (selected P X)) R := by
  obtain ⟨k,w,rfl⟩ := v
  obtain ⟨r,_,m⟩ := prepared a₀ b
  have h := w.correct m (direct_ok a₀ b.used b.clean b.saved)
  exact survey_congr (r.symm.sub sdiff_subset) b.after.alt h.1

end Patch

end
end FastLDMI.Blocking.Tree
