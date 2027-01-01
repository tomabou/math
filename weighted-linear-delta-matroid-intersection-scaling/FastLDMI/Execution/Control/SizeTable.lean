import FastLDMI.Execution.Control.Selection
import FastLDMI.Window.Stations.Task
import FastLDMI.Global.Raw.Controller

/-! Every returned size entry counts a subset of the physical axis or is zero, including inactive slots read by an eager mask filter. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

open Tier.Emit Global Numeric.Entry Numeric.Entry.Code Numeric.Dispatch

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000

variable {K : Type} [Field K] [DecidableEq K] {M : ℕ}

theorem sizes_bound (B : HeapTree (width m i) m) (D : SiteGrid (Term m i) (Fin i) (Fin m))
    (l : Mask (width m i)) (z : Fin m → ℕ)
    (v : Gliding.Stations.sizes (ordinal m) (both m i) (ordinal (width m i)) M
      (B,D,l) z j) : ∀ a, z a ≤ Fintype.card (Point m i) := by
  have e := v.1
  change (Gliding.Stations.assess (ordinal m) (both m i)
    (ordinal (width m i)) M B D l).val = z at e
  rw [← e,Gliding.Stations.assess_val]
  intro a
  split
  · exact Finset.card_le_univ _
  · exact Nat.zero_le _

theorem stored_sizes (p : Global.Bank m i K)
    (meter : p.motion.sizes =
      Gliding.Stations.sizes (ordinal m) (both m i) (ordinal (width m i)) M)
    (x : ChartNode m i (Raw.Page m i K)) (v : Raw.Page m i K)
    (r : (Raw.machine p).call x .sizes v j) :
    ∀ a, (Raw.machine p).views.size v a ≤ Fintype.card (Point m i) := by
  change execute p x.tree x.raw .sizes v j at r
  obtain ⟨w,_,c,_,step,_⟩ := r
  change command p x.tree w .sizes v c at step
  rw [command] at step
  obtain ⟨z,_,_,⟨k,h,_⟩,⟨e,_⟩,_⟩ := step
  rw [meter] at h
  rw [e]
  exact sizes_bound x.tree w.grid w.mem.active z h

end FastLDMI.Steps.Arithmetic
