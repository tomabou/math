import NR53.TieLabStockIssue

/-! Apply the general exponent fifteen and the quiet exponent fourteen to the same directory and unmasked search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
section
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
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

include service₀

theorem broad (lim : Limits δ K₀ opt.1 n N N₀ d H r)
    (p : 0 < opt.1) (de : 0 < δ) (l₀ : 6 ≤ K₀) :
    machine.InTime (start c x₀ d r l b.2.2 opt) K₀ N₀ 15 :=
  service₀.source.large service₀.solved service₀.change lim p de service₀.bill rfl l₀

theorem quick (z : Quiet c root t₁ r l v.2 (opt.1^8) Z E₀ E₁) :
    (cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l v).short = true := by
  rw [service₀.visible.short]
  exact service₀.source.fast service₀.multiple service₀.solved (service₀.visible.quiet z)

end Served
end

/-! Separate the saved book of the old stock from the projected towers of the current tableau. -/
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}
open Refill
variable {x : Cabinet F} {u : I → Cabinet F} {p : I → Slim.Start F}

structure Mapped (x : Cabinet F) (z : Slim.Start F) : Prop where
  fits : Slim.Fits z
  piles : x.2 = z.1.1.1.1.towers

theorem Mapped.of_access {b : Reading F} (h : Window.Access b z) :
    Mapped (Branched.start b.1.1 0) z := ⟨h.fits,h.towers⟩

def presentCost (z : Slim.Start F) : ℝ := Fast.timing z.1.1.1
def presentDepth (z : Slim.Start F) := logFactor z.1.1.1.2.1.1

theorem present_le (z : Slim.Start F) : presentCost z ≤ Slim.bookCost z.1 := by
  have d := (Slim.step_size z.1).2.2
  have t : (z.1.1.1.1.count:ℝ) ≤ ((z.1.1.1.1.count:ℝ)+1)*Slim.stepTime z.1 :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) d)
  apply le_trans _ (Slim.book_room z.1)
  rw [presentCost,Fast.timing,add_comm]
  exact add_le_add le_rfl t

theorem presentDepth_le (z : Slim.Start F) : presentDepth z ≤ Slim.tariff z.1 :=
  Nat.le_add_right _ _

end

end NR53.Branched.Rescan.Period.Stock
