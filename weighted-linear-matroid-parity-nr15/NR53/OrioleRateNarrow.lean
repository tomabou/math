import NR53.OrioleRateBroad
import NR53.MerlinStampActual

/-! Use entry and exit discrepancies, the drop in singles, and the cut count only in the ordinary case. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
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

namespace Stock

structure Quiet (c : Stock F) (root : Fin n → Fin n) (t₁ : Palette n m)
    (r : ℕ) (l l' : Answer) (B₀ : ℕ) (Z E₀ E₁ : Selection m) : Prop where
  cover : ∀ i k, t₁.role i = some k → k ∈ E₀ ∨ k ∈ E₁
  pins : (Stamp.pins root c.virtual).card ≤ B₀
  entry : mismatch (chosen m l.1) Z E₀ < B₀
  exit : mismatch (chosen m l'.1) Z E₀ < B₀
  fee : mismatch (chosen m l.1) (chosen m l'.1) E₁ ≤
      (chosen r l.2).card - (chosen r l'.2).card
  drop : (chosen r l.2).card - (chosen r l'.2).card < B₀

theorem Stage.watched (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (j : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q₀)
    (z : Residual k₀ (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) (m+n) r l
      (startHubs R x₀.1.1) (others R g₀) e₀ (axisPrice n x₀) (Front.paint n x₀.1.1)
      (matrixForm D₀.form) Q₀ t₁.keys.fee v)
    (w : Quiet c root t₁ r l v.2 B₀ Z E₀ E₁) :
    usedLabels (m+n) v.1 ≤ 4*B₀ :=
  Stamp.watched j.lit h.image.pins h.image.fixed w.cover z w.pins w.entry w.exit w.fee w.drop

end Stock

end NR53.Branched.Rescan.Period
