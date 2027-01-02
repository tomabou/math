import NR53.TieLabStockBranch
import NR53.GrebeReadyInitial

/-! Relate the root problem to actual feasible completions. Only singleton sets matter, so hidden cards need not coincide with their virtual representatives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {pile : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
open Rack
variable {B₀ : ℕ} {Ω : Form F (Fin n → F)}
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
variable {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {S₁ T₂ : Selection r} {J₁ J₂ : Selection m}
  {f₁ : ↥S₁ → Fin n} {d₁ : IndexStack F}
open scoped symmDiff
variable {r₀ : ℕ} {v' : Recovery.Extract.Readout F}

section

def Reflects (R : Hubs D₀ G) (x : Cabinet F) (g : Fin n → Prop)
    (u : ↥(chosen r l.2) → Fin n)
    (A : Mat F r m) (w : Fin m → ℤ) (D : Prices r e) (J : Selection m) :=
  ∀ T, T ⊆ chosen r l.2 →
    (Achievable (startHubs R x.1.1) (others R g) u T ↔
      ∃ K, Tight A w D J (chosen r l.2) K T)

theorem reflects_chart (a₁ : Branched.Chart A₂ cost J₁ (chosen r l.2) D₂ z₀ R P₀ g₀ q₀ g₁)
    (good : Feasible A₂ cost D₂ J₁ (chosen r l.2))
    (v : x₀.1.1 = (Branched.start z₀ 0).1.1) :
    Reflects (l:=l) R x₀ g₀ (fun i => q₀ (g₁ i)) A₂ cost D₂ J₁ := by
  intro T h
  rw [v]
  exact reachable a₁ good h

namespace Served
variable (report : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)
include report

theorem alternative :
    let z := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
    Minimal (startHubs R x₀.1.1) (others R g₀) e₀ (chosen r v.2.2) ∨
      stopAt k₀ z ≠ z.1.r ∧ stopAt k₀ z ≤ z.1.length (resolve k₀ z) ∧
        0 < z.1.profit (resolve k₀ z) := by
  dsimp only
  rw [report.visible.rows,← report.solved.1]
  exact report.solved.2.2.2.2.2.2

end Served

end

/-! A masked report gives an actual reachable singleton set. Minimality transfers to every real tight support with that set. -/
namespace Served
variable (report : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)
  (eqv : Reflects (l:=l) R x₀ g₀ e₀ A₂ cost D₂ J₁)

include report eqv

theorem best_for (t : Tight A₂ cost D₂ J₁ (chosen r l.2) J₂ (chosen r v.2.2)) :
    let z := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
    MaxTie A₂ cost D₂ J₁ (chosen r l.2) J₂ (chosen r v.2.2) ∨
      stopAt k₀ z ≠ z.1.r ∧ stopAt k₀ z ≤ z.1.length (resolve k₀ z) ∧
        0 < z.1.profit (resolve k₀ z) := by
  dsimp only
  refine report.alternative.imp_left (fun h => ⟨t,?_⟩)
  exact fun K T h₀ => h T h₀.sub ((eqv T h₀.sub).mpr ⟨K,h₀⟩)

theorem no_move (good : Feasible A₂ cost D₂ J₁ (chosen r l.2))
    (p : ¬ (chosen r v.2.2).card < (chosen r l.2).card) :
    chosen r v.2.2 = chosen r l.2 ∧ Exhausted A₂ cost D₂ J₁ (chosen r l.2) := by
  have u := le_of_not_gt p
  have a := Finset.eq_of_subset_of_card_le report.subset u
  have h := report.best_for eqv (J₂:=J₁) (by rw [a]; exact Tight.refl good.basis)
  rcases h with h|⟨_,_,k⟩
  · rw [a] at h
    exact ⟨a,h.exhausted⟩
  have v₀ := report.profit
  dsimp only at v₀
  omega

end Served

end NR53.Branched.Rescan.Period.Stock
