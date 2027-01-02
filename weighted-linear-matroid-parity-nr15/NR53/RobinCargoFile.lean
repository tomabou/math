import NR53.OrioleFreightBoard
import NR53.RobinSplitDepth
import NR53.OrioleRateNarrow

/-! Algorithmic input to a reversal. Both branches read only thin cells and the actual choices. Scalars in the branch test are computed from the two bit vectors. -/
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
variable {μ : Fin n → Fin n} {peel : Reduce.Peel.State F}
open Repair.Actual
open Repair.Actual.Gauge
variable {board : Flip.Board F}
open Repair Phys.Reader.Collect.Splitter
variable {r₀ h : ℕ} {old : Cabinet F} {ρ : Fin n → ℕ}
  {flags : WaveFlags}
open Postorder.Split.Pages
namespace Stock

section

abbrev Cargo (F : Type) :=
  ((ℕ × ℕ) × ℕ × ℕ) × (Stock F × Cabinet F) ×
    (Tableau F × Addr × Mem ℕ) × Answer × Recovery.Extract.Readout F

def cargo (u : ℕ) (n m r : ℕ) (c : Stock F) (x₀ : Cabinet F) (y₀ : Tableau F)
    (b : Addr) (u₀ : Mem ℕ) (l : Answer) (v : Recovery.Extract.Readout F) : Cargo F :=
  (((n,m),r,u),(c,x₀),(y₀,b,u₀),l,v)

namespace Cargo
variable (a : Cargo F)

def fromCabinet := (a.1,(a.2.1.1,Uncut.thin a.2.1.2),a.2.2)
def args := shipment a.1.1.1 a.1.1.2 a.1.2.1 a.2.1.1 a.2.1.2
  a.2.2.1.1 a.2.2.1.2.1 a.2.2.1.2.2 a.2.2.2.1 a.2.2.2.2
def launch := actual a.1.1.1 a.1.1.2 a.1.2.1 a.2.1.1 a.2.1.2
  a.2.2.1.1 a.2.2.1.2.1 a.2.2.1.2.2 a.2.2.2.1 a.2.2.2.2
def cells := (Uncut.thin (a.2.1.1.strip a.2.1.2)).2
def depth := Roll.depth (Roll.layer (a.2.1.1.strip a.2.1.2))
def labels := usedLabels (a.1.1.2+a.1.1.1) a.2.2.2.2.1
def drop := (chosen a.1.2.1 a.2.2.2.1.2).card - (chosen a.1.2.1 a.2.2.2.2.2.2).card
def short := decide (a.labels ≤ 4*a.1.2.2^8) && decide (a.drop ≤ a.1.2.2^8)

structure Sound (r₀ H d N : ℕ) : Prop where
  size : a.2.1.1.1.1.1 = a.1.1.1
  marked : Dispatch a.args r₀ (H+2) d N
  smooth : Wave.Allowed a.launch a.cells r₀ N
  log : logFactor a.depth ≤ 8*logFactor (200*N)
  shallow : Compressed.Shallow a.launch.operand (4*(H+2)+5+d)
  pivots : ∃ Z, Wave.Eligible a.launch a.cells a.depth Z ∧
    (Flip.build a.launch.flipArg).2.1.1 = Z.length + a.drop ∧ Z.length ≤ 2*a.labels

end Cargo

end

/-! Derive the compressed depth and pivot bounds at the real address of the selected support. -/
theorem Stage.payload [NeZero n]
    (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (w : Background n N d r₀ c x₀)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q₀)
    (sol : Residual k₀ o (m+n) r l (startHubs R x₀.1.1) (others R g₀) e₀
      (axisPrice n x₀) (Front.paint n x₀.1.1) (matrixForm D₀.form) Q₀ t₁.keys.fee v)
    (p : (chosen r v.2.2).card < (chosen r l.2).card) :
    (cargo opt.1 n m r c x₀ y₀ b u₀ l v).Sound r₀ H d N := by
  obtain ⟨a,f,g,d₀,s,z,t,j,u⟩ := h.loadout w j₁ sol p
  exact ⟨a,f,g,d₀,LocalPath.shallow t.valid s,z,t,j,u⟩

theorem Stage.fast
    (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q₀)
    (sol : Residual k₀ (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) (m+n) r l (startHubs R x₀.1.1) (others R g₀) e₀
      (axisPrice n x₀) (Front.paint n x₀.1.1) (matrixForm D₀.form) Q₀ t₁.keys.fee v)
    (z : Quiet c root t₁ r l v.2 (opt.1^8) Z E₀ E₁) :
    (cargo opt.1 n m r c x₀ y₀ b u₀ l v).short = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h.watched j₁ sol z),decide_eq_true z.drop.le⟩

end Stock

end NR53.Branched.Rescan.Period
