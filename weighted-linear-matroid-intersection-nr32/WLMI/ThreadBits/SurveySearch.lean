import WLMI.ThreadBits.SurveyOps

/-! # All search steps, including the last unsuccessful attempt -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K] {n h l d k N : ℕ}
    {J : Three.Kit K n d N h l} {P : Conga.Inserter J k (k+1)} {A : Three.Book K n h}

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def seekCost (n N h k : ℕ) := h+n*cost N h k+(n+1)*(3*cost N h k)

namespace Ops
variable (D : Ops J k P)
include D

theorem trio : Easy (tree (Three.trio J P)) (3*cost N h k) := by
  have a := Easy.after (show clean (.pair (.atom .fst)
    (.seq (.atom .snd) (.atom .fst))) from rfl) D.operation
  exact (Easy.seq (Easy.fst a rfl) (Easy.seq (Easy.fst a rfl) D.operation)).mono (by omega)

theorem seeds : Easy (tree (Three.build J P)) (h+n*cost N h k) :=
  Easy.fold (Easy.after rfl D.spawn) (Easy.after rfl D.operation)

theorem step (hA : Buffers.Plain A) : Easy (tree (Three.step J P A)) (3*cost N h k) := by
  apply Easy.either
  · exact clean.seq (clean.pair rfl (clean.seq rfl D.lookup)) rfl
  · exact Easy.after (clean.pair (clean.seq rfl hA.change) rfl)
      (Easy.before (Easy.snd rfl (Easy.after rfl D.trio)) rfl)
  · exact (Easy.free (clean.seq (clean.pair (clean.seq rfl hA.unload) rfl) rfl)).mono
      (Nat.zero_le _)

theorem search (hA : Buffers.Plain A) : Easy (tree (Three.search J P A)) (seekCost n N h k) :=
  Easy.repeatUntil (Easy.snd (clean.seq rfl hA.make) D.seeds) (D.step hA)

end Ops

theorem seek (G : Three.Gear n N h k) (d l : ℕ) :
    Easy (tree (Three.seek G K d l).body) (seekCost n N h k) := by
  have hn := G.pos
  have hs := G.space
  have hh := G.height
  let J := Three.make G K d l
  have D : Devices J := devices (by omega) (by omega) (by omega)
  exact (D.ops k G.size G.depth).search (Buffers.balanced h hn (by omega))

end WLMI.ThreadBits.Scanning
