import FastLDMI.Audit.OverlaySteps.Parents
import FastLDMI.Audit.OverlaySteps.Sweep
import FastLDMI.DTree.Race

/-! The time of the explicitly written first snapshot is included
in the actual cost of the nested shortest augmentation search.
No alternating or liveness hypothesis is needed on startup. -/

namespace FastLDMI.Audit.OverlaySteps
open LDMI HI HI.Code

variable {K : Type} [Field K] [DecidableEq K] {m n : ℕ}
local notation "W" => HI.V (Fin m) (Fin n) (HI.Code.Bank (Fin n))

theorem search_init (A : DTree.Match.Ground K m n) (tmp : W → W → K) (stale : W → ℕ) :
    let z := DTree.Match.race m n
    let y := boot z K A tmp stale
    y.value.Represents (z.begin A).board.matrix ∧
    y.value.stamp = (z.begin A).board.level ∧
    y.time = (loadTable z K).time A + (zeros z K).time A ∧
    y.time ≤ (DTree.Match.search A).cost := by
  let z := DTree.Match.race m n
  obtain ⟨e,s⟩ := boot_live z K A tmp stale
  exact ⟨e,s,(boot_exact z K A tmp stale).2,boot_in_solve z K A tmp stale⟩

end FastLDMI.Audit.OverlaySteps
