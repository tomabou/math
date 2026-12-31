import NR53.TieLabStockTransfer
import NR53.RobinCargoFile
import NR53.OrioleOriginAttain

/-! Replacing a recovery witness by a finite mask report preserves the exchange and its two size diagnostics. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
section
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}
open NR53.Branched.UpperFile
variable {v' : Recovery.Extract.Readout F} {j : ℕ}
namespace Cargo
variable {x : Cargo F} {D H : ℕ}

def replace (x : Cargo F) (v : Recovery.Extract.Readout F) : Cargo F :=
  (x.1,(noBook x.2.1.1,x.2.1.2),x.2.2.1,x.2.2.2.1,v)

abbrev Matches (x : Cargo F) (v : Recovery.Extract.Readout F) :=
  Agrees x.1.1.2 x.1.1.1 x.1.2.1 x.2.2.2.2 v

theorem same_wave (h : x.Matches v) : (x.replace v).launch = x.launch := by
  unfold launch actual
  exact h.attached _ _ _ rfl

theorem same_labels (h : x.Matches v) : (x.replace v).labels = x.labels := h.used

theorem same_drop (h : x.Matches v) : (x.replace v).drop = x.drop :=
  congrArg (fun s => (chosen x.1.2.1 x.2.2.2.1.2).card - Finset.card s) h.rows

theorem same_short (h : x.Matches v) : (x.replace v).short = x.short := by
  rw [short,short,same_labels h,same_drop h]
  rfl

end Cargo
end

/-! Dispatch and both pivot estimates depend only on the retained masks and the visible cabinet. -/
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

namespace Cargo

theorem Sound.replaced {x : Cargo F} (s : x.Sound r₀ H d N) (g : x.Matches v) :
    (x.replace v).Sound r₀ H d N := by
  refine ⟨s.size,⟨s.marked.lower,s.marked.clipped,s.marked.width,s.marked.rank⟩,?_,
    s.log,?_,?_⟩
  · rw [same_wave g];exact s.smooth
  · rw [same_wave g];exact s.shallow
  rw [same_wave g,same_drop g,same_labels g]
  exact s.pivots

end Cargo

/-! Compatibility of the retained output with the quiet case, history intervals and branch predicates. -/
namespace Agrees
variable (g : Agrees m n r v v')

include g

theorem quiet (u : Quiet c root t₁ r l v'.2 B₀ Z E₀ E₁) :
    Quiet c root t₁ r l v.2 B₀ Z E₀ E₁ := by
  refine ⟨u.cover,u.pins,u.entry,?_,?_,?_⟩
  · rw [← g.originals];exact u.exit
  · rw [← g.originals,← g.rows];exact u.fee
  rw [← g.rows];exact u.drop

theorem short (u : ℕ) :
    (cargo u n m r (noBook c) x₀ y₀ b u₀ l v').short =
      (cargo u n m r c x₀ y₀ b u₀ l v).short :=
  Cargo.same_short (x:=cargo u n m r c x₀ y₀ b u₀ l v) (v:=v') g

end Agrees

/-! One record links the abbreviated output to the complete run, the original optimality witness and the same cost ledger. -/
structure Served (R : Hubs D₀ G) (x₀ : Cabinet F) (c : Stock F)
    (t₁ : Palette n m) (b : Addr) (u₀ : Mem ℕ) (root : Fin n → Fin n)
    (y₀ : Tableau F) (g₀ : Fin n → Prop) (q₀ : Fin n → Fin n)
    (r : ℕ) (l : Answer) (e₀ : ↥(chosen r l.2) → Fin n)
    (opt : ℕ × ℕ × Bool) (H N d : ℕ) (machine : Engine F k₀ δ)
    (Q₀ : G → Tagged F (Fin n) (Fin (m+n))) (v : Recovery.Extract.Readout F) : Prop where
  source : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d
  visible : Agrees m n r (machine.read (start c x₀ d r l b.2.2 opt)) v
  multiple : Multiple δ machine.machine.small H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q₀
  solved : Residual k₀ (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) (m+n) r l
    (startHubs R x₀.1.1) (others R g₀) e₀ (axisPrice n x₀) (Front.paint n x₀.1.1)
    (matrixForm D₀.form) Q₀ t₁.keys.fee (machine.read (start c x₀ d r l b.2.2 opt))
  change : Active n m r c x₀ b u₀ root y₀ l e₀ (machine.read (start c x₀ d r l b.2.2 opt))
    (matrixForm D₀.form) (scope R (others R g₀))
  bill : machine.paid (smallFee δ H N) (rowCount (columns n x₀)) N d (13*n)
    (start c x₀ d r l b.2.2 opt)

/-! The finite report of the chosen engine contains a certified solution, its support counts and its billed run. -/
theorem Stage.span (v₀ : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d) :
    (start c x₀ d r l b.2.2 opt).span = m+n+r := by
  change c.1.1.2 + c.1.1.1 + r = _
  rw [v₀.display.tags,v₀.display.size]

theorem Stage.serve (v₀ : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (kp : 0 < k₀) (de : 0 < δ) (sub : SubtreeEstimate δ) (machine : Engine F k₀ δ) :
    ∃ Q₀, Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀
      (machine.report (start c x₀ d r l b.2.2 opt)) := by
  obtain ⟨Q₀,g,y,t,f⟩ := v₀.go kp de sub machine
  exact ⟨Q₀,v₀,machine.agrees v₀.span.symm.le,g,y,t,f⟩

/-! Profit, removed rows and the real and virtual label changes refer to the same chosen bit vectors. -/
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

include service₀

theorem picked {j : ℕ} (h : j ≤ m+n) :
    chosen j v.2.1 = chosen j l.1 ∆ chosen j v.1.2.2.2 := by
  rw [service₀.visible.pairs h,service₀.visible.names h]
  exact service₀.solved.2.2.1 _ h

theorem subset : chosen r v.2.2 ⊆ chosen r l.2 := by
  rw [service₀.visible.rows];exact service₀.solved.2.2.2.1

theorem profit :
    let o := Packing.dispatch (order (start c x₀ d r l b.2.2 opt))
    (chosen r v.2.2).card + 2*o.1.profit (resolve k₀ o) = (chosen r l.2).card := by
  dsimp only
  rw [service₀.visible.rows,← service₀.solved.1]
  exact service₀.solved.2.2.2.2.2.1

theorem physical [NeZero n] (w : Background n N d r₀ c x₀)
    (p : (chosen r v.2.2).card < (chosen r l.2).card) :
    (cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l v).Sound r₀ H d N := by
  rw [service₀.visible.rows] at p
  have t := service₀.source.payload w service₀.multiple service₀.solved p
  exact t.replaced (v:=v) service₀.visible

end Served

end

end NR53.Branched.Rescan.Period.Stock
