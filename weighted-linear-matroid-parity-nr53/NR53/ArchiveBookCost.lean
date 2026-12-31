import NR53.ArchiveCatalogue
import NR53.ArchiveAssemble

/-! Shared rows are copied in total linear time. At most one descriptor per axis is appended in a pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}

theorem fixed_noPath : Fixed F (fun _ : X => noPath F) := by
  have z := Fixed.num (X:=X) (F:=F) 0
  have c := z.pair z
  have e := (z.pair (z.pair (z.pair (.lit 0)))).pair (z.pair (c.pair c))
  exact fixed_nil (z.pair (z.pair e))

end NR53.Front.Archive
