import FastLDMI.Global.Concrete.Settings
import FastLDMI.Audit.ChoiceErase.Ray
import FastLDMI.Audit.ChoiceErase.Reserve

/-! # Vector-only contract for the compiled weighted routine -/

namespace FastLDMI.Audit.ChoiceErase
open Global Global.Concrete Global.Finder Global.Spiral
open Blocking.Tree.BandInput.Swift (Reader)
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {ω : Reader}
    {p : TS2.Plant.Code} {v : p.Valid} (x : Settings ω p v)
    {s : Tied.Source K} {N m i a f H h c : ℕ}

/-- The weighted client actually receives this task, which is specified solely
from the algorithm, its numerical parameters, and lower-order procedures. -/
theorem desk_task (m i N a : ℕ) (s : Tied.Source K) :
    ((x.val.fill ω p v).desk m i N s).process a =
      let q := TS2.Rates.family x.val.tied
      p.weighted (Point m i) K (pointOrder m i) N a
        (q.weighted K N a (TS2.Stitch.answers p q s N)) := rfl

theorem desk_verified (b : (TS2.Rates.family x.val.tied).Valid K N a h c f)
    (y : s.Legal N H h c) (d : a ≤ H) (n : 0 < N)
    (l : a ≤ Fintype.card (Point m i)) (t : Fintype.card (Point m i) ≤ N) :
    DirectVerified (((x.val.fill ω p v).desk m i N s).process a) N f c :=
  verified_iff.mp (TS2.Stitch.verified v b y d n _ (pointOrder m i) l t)

/-- Recursive compilation can use the handler without the semantic reserve
at every recursion depth, with *the full same* output and time relations. -/
theorem compiled_direct :
    compiled x = directProgram (x.val.fill ω p v) x.property := rfl

end
end FastLDMI.Audit.ChoiceErase
