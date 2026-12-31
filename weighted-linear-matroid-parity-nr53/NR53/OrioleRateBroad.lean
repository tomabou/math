import NR53.OrioleScreenEntry
import NR53.MerlinLengthAll

/-! The selected row bound applies to the actual readout even when a period must be restarted. -/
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

theorem Stage.labels (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (a₁ : Active n m r c x₀ b u₀ root y₀ l e₀ v (matrixForm D₀.form) (scope R (others R g₀))) :
    usedLabels (m+n) v.1 ≤ 6*opt.1^12 := by
  obtain ⟨a,h₁⟩ := h.locate
  obtain ⟨X,P,A₀,_,j⟩ := a₁
  have z : usedLabels (m+n) v.1 ≤ 6 * Fintype.card {i // columns n x₀ i = true} :=
    Wave.Requesting.labels (x:=wave n c x₀ y₀ u₀) j h₁
  rw [sides_count] at z
  have := rows_height x₀ n
  have := h.request.cap
  omega

theorem Stage.broad (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (z : Residual k₀ (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) (m+n) r l
      (startHubs R x₀.1.1) (others R g₀) e₀ (axisPrice n x₀) (Front.paint n x₀.1.1)
      (matrixForm D₀.form) Q₀ t₁.keys.fee v)
    (a₁ : Active n m r c x₀ b u₀ root y₀ l e₀ v (matrixForm D₀.form) (scope R (others R g₀))) (l₀ : 6 ≤ K₀) :
    Counts m n K₀ 12 (start c x₀ d r l b.2.2 opt) v :=
  Counts.broad (h.request.legal h.display.lit) z.2.1 l₀ (h.labels a₁)

end Stock

/-! All inputs, including the two boundary bands and exceptional exchanges, allow the exponent fifteen in the scale parameter. -/
section
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
namespace Stock

def Engine.InTime (machine : Engine F k₀ δ) (a₀ : Launch F) (K₀ N₀ o : ℕ) :=
  ((machine.code.run a₀).2:ℝ) ≤ machine.coeff K₀ *
    ((Packing.work k₀ o (order a₀):ℝ)*NR53.Interval.rate δ a₀.2.2.1 N₀)

theorem Stage.large (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (z : Residual k₀ (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) (m+n) r l
      (startHubs R x₀.1.1) (others R g₀) e₀ (axisPrice n x₀) (Front.paint n x₀.1.1)
      (matrixForm D₀.form) Q₀ t₁.keys.fee v)
    (a₁ : Active n m r c x₀ b u₀ root y₀ l e₀ v (matrixForm D₀.form) (scope R (others R g₀)))
    (lim : Limits δ K₀ opt.1 n N N₀ d H r)
    (p : 0 < opt.1) (de : 0 < δ)
    (u : machine.paid (smallFee δ H N) (rowCount (columns n x₀)) N d (13*n)
      (start c x₀ d r l b.2.2 opt))
    (reply : (machine.code.run (start c x₀ d r l b.2.2 opt)).1 = v) (l₀ : 6 ≤ K₀) :
    machine.InTime (start c x₀ d r l b.2.2 opt) K₀ N₀ 15 := by
  obtain ⟨pieces,y⟩ := h.image.branches
  apply Engine.total (i₁:=12) (t₀:=15) (o:=15) h.display y lim h.request p de
    (by decide) (by norm_num) le_rfl (by decide) u
  rw [reply]
  exact h.broad z a₁ l₀

end Stock
end

end NR53.Branched.Rescan.Period
