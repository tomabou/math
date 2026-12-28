import GMP.Batch.Band
import UMP.HIWallBuild

/-!
# From an actual logged HI contact to the capped shell program

Only the candidate lists and their numerical representatives come from
the local wall routine. The column families, shell widths, grades and
bipartition are deduced from the logged contact, even at distance three.
-/

namespace GMP.Batch

open UMP UMP.HI UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Shell.ChainWidth UMP.Augment UMP.Dictionary
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [DecidableEq F] {n r N j : ℕ} {s : Selection n}
    {A : PairMatrix F r n} {Z : Finset (Fin r)} {t : State (Node n r N) F}
    {ps : List (Frozen.Pivot (Node n r N))} {h : Completed A s Z}

/-- Staged bases are sufficient, with no assumption about the sweep. -/
theorem staged (rd : Layers.Ready A j s)
    (c : Contacts h t j ps) (levels : GoodLevels s Z t j)
    (order : LinearOrder (ShellGroup s Z t j))
    {T : ∀ i, Fin (cutoff c i) → List (Selection n)}
    {y : ShellGroup s Z t j → Selection n → Node n r N ⊕ Node n r N → F}
    (built : StagedBases T (groupOf s Z t j) (groupColumn s Z t j ps))
    (buds : ∀ H b, BudSites T ps H b)
    (rep : MatchesMenu (Layout.staged T) (groupColumn s Z t j ps) y) (k : ℕ) :
    Measured h j k (applyPass (c.scaledStagePass order T y) k) := by
  let := imposed order
  obtain ⟨law,grade,bi⟩ := ports_law c
  have span (i) : (ports c).start i + ceiling T i ≤ 2*j+1 :=
    (Nat.add_le_add_left (ceiling_le T i) _).trans (c.cutoff_cap i)
  exact scaled rd built.genuine built.nodup (c.contracts levels) law
    (built.spans (c.cutoff_stop levels)) span tipBit_le grade bi
    (fun i => Classical.choice (c.paid_side levels built buds i true))
    (fun i => Classical.choice (c.paid_side levels built buds i false)) rep k

variable {f : ℕ} {T : Stored.Packed F s Z} {x y : Node n r N}
    {ds : List (Step2 (Node n r N))} {a : WallOutput s Z t j}

/-- Entry point for a bottom-up family of wall records. -/
theorem shell (rd : Layers.Ready A j s) (h : Completed A s Z)
    (good : Stored.unpack T = fundamental h) (bound : 2*n ≤ N)
    (hit : (scheduleLog T N f).1 = .hit (t,ds) j x y)
    (localOK : a.Local (ds.map Step2.pivot)) (k : ℕ) :
    Measured h j k (applyPass (a.pass (ds.map Step2.pivot)) k) := by
  let c := scheduleLog_contacts h good bound hit
  have levels := schedule_levels h good bound (scheduleLog_hit hit).1
  rw [WallOutput.pass_eq a c]
  exact staged rd c levels _ (localOK.bases c levels)
    (bud_sites_general h good bound hit _) (localOK.rays c) k

end GMP.Batch
