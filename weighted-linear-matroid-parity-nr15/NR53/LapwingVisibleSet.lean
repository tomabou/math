import NR53.DunlinAtlasDictionary
import NR53.TieLabStockWindow
import NR53.LapwingClockData

/-! Visible pairs are determined once by the source atlas, even when the labels are renumbered. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}

variable {o : Atlas F V n r p}

open Skew.Hubs Front Phys NR53.Branched.Rescan.Period Recovery.Extract
variable {I G₀ : Type} [Fintype I] {W₀ : Family F (Fin m) I}
  {R : Hubs W₀ G₀} {x : Cabinet F} {P : G₀ → FamilyOut F (Fin m)}
  {g₀ : Fin m → Prop}
open Substitute.Pool Ordinary
variable {i : Fin p} {stock : Stock F} {addr : Addr} {lit : Mem Bool}

def Atlas.visible (o : Atlas F V n r p) : Selection p :=
  univ.filter fun i => ¬ ∃ g, (Branched.layout o.task).leg (i,false) ∈ o.base.area g

theorem Atlas.on_screen : i ∈ o.visible ↔
    ¬ ∃ g, (Branched.layout o.task).leg (i,false) ∈ o.base.area g := by
  simp only [visible,mem_filter,mem_univ,true_and]

theorem Atlas.Sound.visible_iff (u : o.Sound A w L J τ e D c root ρ π q χ Q B₀ M) :
    i ∈ o.visible ↔ (Branched.layout τ).leg (i,false) ∉ c.hidden := by
  rw [Atlas.on_screen,u.synced.hidden]
  simp_rw [u.leg]

theorem Atlas.window_eq {litLen : Mem ℕ} (legs : ∀ i, e ((Branched.layout τ).leg i) =
      (Branched.layout o.task).leg i)
    (clock : AtClock e o.base D stock.virtual ρ π χ litLen)
    (names : Branched.Names (Branched.layout τ) addr) :
    Stock.window p stock addr = o.visible := by
  ext i
  rw [Stock.in_window,names.tip,Bool.eq_false_iff,Ne,clock.cut ((Branched.layout τ).leg (i,false)),Atlas.on_screen]
  simp_rw [legs]

end NR53.Wedge.Spin.Deferred.Ledger
