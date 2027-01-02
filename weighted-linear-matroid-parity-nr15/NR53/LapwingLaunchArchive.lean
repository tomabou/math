import NR53.LapwingRequestSeed
import NR53.GrebeFirstField
import NR53.WideLabLedgerArchive

/-! Index the first lower ledger directly by the pivot array, certifying coverage and the original column orientation. -/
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
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool

namespace Projection

theorem Starting.archive (b : Starting a z N A w τ C s) (q : Current a A w L z) :
    ∃ (R₀ : Recovery.Region) (ν : Pivots a z → R₀.H)
      (P₀ : Pivots a z → Tagged F (Fin (width z)) (Fin a.1.2))
      (B : Base (Pivots a z) (width z)),
      (∀ i, (B.axis i).val = (Tables.leaves (entryTables a z)).2 i.val) ∧
      Ledger.Recipe B (cabinet z) C (Recording.label τ) s (height z) a.1.2
        (a.2.1.1^2) (a.2.1.1^4) z.2.2 (savedDepth a z) (Branched.ticket τ) R₀ ν P₀ := by
  obtain ⟨j,r,l,p,lab,f,cuts,reg⟩ := b.cut
  obtain ⟨B,eq,h⟩ := Ledger.archive b.check (sizes q) b.signs.symm lab.inj cuts
    (fun i d v => (lab.range i).mp (mem_filter.mpr ⟨mem_univ _,d,v⟩)) reg
  exact ⟨r,l,p,B,by rw [eq];exact f,h⟩

end Projection

end NR53.Branched.Rescan.Period
