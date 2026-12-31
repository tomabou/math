import Rank2.OnlineMerge.Move
import Rank2.Merge.Step
import Rank2.Auto.Assoc

/-! The final copy of a nonempty output pays for scheduling its two
subcalls. A zero-size query is handled separately. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Merge
variable {n k s c u r N M d t : ℕ} {B : UniformMM.Config}

theorem fork_read {p : Proc d t n c u r} {q : Proc d t k c u r}
    (z : Kit (n+k) c u r) : AtLeast (fork p q z) (n+k) := by
  unfold fork
  dsimp only
  apply AtLeast.weaken (AtLeast.keep (AtLeast.none _)
    (AtLeast.seq (AtLeast.none _) (AtLeast.tab _)))
  rw [Fintype.card_fin]
  omega

noncomputable def startLeft (d t n k c u r : ℕ) :
    Code (Input d t (n+k) c u r) (Input d t n c u r) :=
  .pair .fst (.tab fun i => .seq (.atIdx .snd i) (crop c u r (Fin.castAdd k)))

noncomputable def startRight (d t n k c u r : ℕ) (z : Kit (n+k) c u r) :
    Code (Both (Input d t (n+k) c u r) (Point n)) (Input d t k c u r) :=
  .pair (.seq .fst .fst) (.tab fun i =>
    .seq (.pair (.atIdx (.seq .fst .snd) i) .snd) (rightCode z))

def sendLeft (d t n k c u r : ℕ) : EC (startLeft d t n k c u r) 256 16 := by
  emit_ec [@cropEC]

set_option maxRecDepth 8192 in
def sendRight (B : UniformMM.Config) (d t n k c u r N M : ℕ) :
    EC (startRight d t n k c u r (kit B (n+k) c u r N M)) 2048 16 := by
  let e : EC (rightCode (n:=n) (k:=k) (kit B (n+k) c u r N M)) 2048 1664 :=
    (rightEC B n k c u r N M).mono (by decide) le_rfl
  emit_ec [e]

@[macro_inline] def forkEC {p : Proc d t n c u r} {q : Proc d t k c u r}
    (B : UniformMM.Config) (N M : ℕ) (hn : 0 < n+k)
    (x : EC p 4096 8) (y : EC q 4096 8) :
    EC (fork p q (kit B (n+k) c u r N M)) 4096 6 := by
  let a := (sendLeft d t n k c u r).mono (d:=4096) (by decide) le_rfl
  let b := (sendRight B d t n k c u r N M).mono (d:=4096) (by decide) le_rfl
  unfold fork
  dsimp only
  refine EC.rebracket (EC.thenWork (d:=256) (a:=53) (b:=2) ?_ ?_ ?_ (by decide) (by decide))
  · exact (a.seq x).keep (EC.snd.pair (b.seq y))
  · exact pasteEC EC.fst EC.snd id (by decide)
  · apply AtLeast.weaken (AtLeast.tab _)
    rw [Fintype.card_fin]
    exact hn

end Rank2.OnlineMerge
