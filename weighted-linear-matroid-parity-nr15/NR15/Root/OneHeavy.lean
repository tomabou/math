import NR15.Root.Entrance
import NR15.Root.ScannedRows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

open DNS.Spine
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {h : I → I} {f : I → F} {G : Finset I} {j : I}

theorem nontrivial (s : Stars K h) (t : Saturated K h f)
    (n : j ∉ G) (u : UnitStar h j (insert j G))
    (e : G.Nontrivial) (all : insert j G = univ) : f j ≠ 0 := by
  obtain ⟨k,v,l,w,z⟩ := e
  exact fun q => z (Booth.sole s t (all ▸ u) q (fun a => n (a ▸ v)) (fun a => n (a ▸ w)))

end NR15.Root.TF
