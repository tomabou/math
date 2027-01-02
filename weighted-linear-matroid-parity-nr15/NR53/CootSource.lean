import NR53.TernInstall
import NR53.TernSource
import NR53.TernCost
import NR53.MagpieCode

/-! Derive a valid enumeration of children from the edited membership lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

open Reserve.Strand

variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}
variable {k₅ k₆ k₇ M₀ M₁ M₂ i₄ : ℕ} {z₀ : Layers} {b₈ : SplitState}
variable {ρ₁ ρ₂ : Fin n → ℕ} {p₁ p₂ : Mem ℕ} {q₁ q₂ : Mem ℕ} {k₈ : Fin n}
  {j₁ j₂ : Fin n} {v₈ : Reserve.Shelf}
open Reserve.Borders
variable {x₀ : Cabinet F} {D₆ : ℕ} {i₆ j₆ k₆ : Fin n}
  {b₆ : Borders.Task F} {f₆ : Fin n → Fin n} {A₆ : Finset (Fin n)}
  {z₆ : Reserve.Shelf}
variable {a₆ : Kit F} {D₇ : ℕ} {o₆ : InOrder w x₀ D₆ a₆}
variable {j₇ : Fin n} {a₇ : Kit F} {b₇ : Borders.Board}
variable {bs : Borders.Lines} {a₈ : Kit F} {C₈ C₉ : ℕ}
variable {order₉ : Bins} {r₉ : w.Docket} {x₉ : Fin n} {N₉ D₉ : ℕ}

def childBook (a : LiveGroups w.childHub a₃) (p : Companions n a₃.1 order₉) :
    w.Docket where
  bins := order₉
  files i := ((p _ (w.childHub i).isLt).2 i.val).mpr ⟨i.isLt,a.key i⟩
  lengths k e := by
    rw [shelf,Reserve.groups,w.next.root.lit.length,← a.identity]
    exact p.lengths e

theorem companion_move (a : Filed f a₃) (b : Filed f₁ a₄) (e : ListsAxes d A)
    (p : Companions n a₃.1 order₉) (t : ∀ i ∉ A, f i = f₁ i) :
    Companions n a₄.1 (revised order₉ a₃ a₄ d.1) := by
  apply p.revise (b₀:=a₃) b.sync
  intro i l h₀
  let j : Fin n := ⟨i,l⟩
  exact (a.key j).trans ((congrArg Fin.val (t j (mt (e.has j).mpr h₀))).trans (b.key j).symm)

theorem companion_release (a : Filed w.guide.stage.pin a₃)
    (b : Filed w.childHub a₄) (e : ListsAxes d (splitting w))
    (p : Companions n a₃.1 order₉) :
    Companions n a₄.1 (revised order₉ a₃ a₄ d.1) := by
  apply companion_move a b e p
  exact fun i h => by_contra (fun u => h (mem_filter.mpr ⟨mem_univ i,u⟩))

end NR53.Front.Look.ScanEnv
