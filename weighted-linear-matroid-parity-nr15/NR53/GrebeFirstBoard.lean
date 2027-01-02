import NR53.GrebeFirstField
import NR53.TieLabStockTrimPay
import NR53.TieLabStockBranch
import NR53.WideLabHiddenProject

/-! Observable results of the period engine. The search bits for virtual IDs need not be a complete set of real pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
namespace Projection

/-! Obtain the projected board by the deterministic hidden-leaf program on the current state. -/
def projected (a : Settings) (z : State F) :=
  Hidden.project (cabinet z) (entryTables a z) z.2.1.2.1.1

theorem Starting.project (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (hi : (live a z).Nonempty) :
    ∃ T, Inverse (cabinet z) C (Recording.label τ) (height z) (a.2.1.1^2) (a.2.1.1^4) T ∧
      Flip.Encodes (projected a z) (exposed C (Recording.label τ) (entryTables a z) T)
        (rowBits (width z) (height z)) := by
  obtain ⟨U,G,t,t₁,D,R,P,g,μ,ι,c⟩ := chart q
  obtain ⟨i,f⟩ := hi
  have : NeZero (width z) := ⟨ne_of_gt (Nat.zero_lt_of_lt (ι ⟨i,f⟩).isLt)⟩
  have j : height z ≤ width z := c.stack.root.data.bound
  obtain ⟨T,h⟩ := inverse_exists b.check j (a.2.1.1^2) (a.2.1.1^4)
  have m : Hidden.Matched (cabinet z) (Recording.label τ) s :=
    Hidden.matched b.sync.pair (b.source.flat_other c)
  exact ⟨T,h,Hidden.correct b.check j rfl b.signs.symm m (fun i => q.sums _ i.isLt)
    (b.encodes q) h⟩

end Projection

end NR53.Branched.Rescan.Period
