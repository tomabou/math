import NR53.TieLabStockWindow

/-! Changing membership outside the saved observation window does not affect the visible error count. -/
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
variable {J₀ V₀ V₁ : Selection m} {j₀ : ℕ}

theorem mismatch_restrict (v : E₀ ⊆ E₁) (J K : Selection m) :
    mismatch J K E₀ ≤ mismatch J K E₁ := by
  rw [mismatch,mismatch,← card_diff,← card_diff]
  apply card_le_card
  intro i x
  have h : i ∈ E₀ → i ∈ E₁ := fun k => v k
  simp only [mem_symmDiff,mem_inter] at x ⊢
  tauto

theorem window_inter (g : J₁ ∩ V₀ = J₂ ∩ V₀) (E : Selection m) :
    J₁ ∩ (E ∩ V₀) = J₂ ∩ (E ∩ V₀) := by
  rw [inter_comm E,← inter_assoc,← inter_assoc,g]

theorem window_same (g : J₁ ∩ V₀ = J₂ ∩ V₀) (E Z : Selection m) :
    mismatch J₁ Z (E ∩ V₀) = mismatch J₂ Z (E ∩ V₀) := by
  rw [mismatch,mismatch,window_inter g E]

theorem window_mismatch (g : J₁ ∩ V₀ = J₂ ∩ V₀) (h : E₀ ∩ V₀ = E₁ ∩ V₀)
    (V₁ : Selection m) : mismatch J₁ E₀ (V₁ ∩ V₀) ≤ mismatch J₂ E₁ V₁ := by
  apply le_trans _ (mismatch_restrict (show V₁ ∩ V₀ ⊆ V₁ from fun _ h => (mem_inter.mp h).1) J₂ E₁)
  rw [mismatch,mismatch,window_inter g V₁,window_inter h V₁]

/-! Charge visible private-pair changes to the actual disappearing singleton indices, even when dormant coordinates differ. -/
set_option maxHeartbeats 480000 in
theorem Stage.quiet (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (cover : ∀ k, k ∈ E₀ ∨ k ∈ V₀) (ctl : Controlled A₂ V₀)
    (pins : (Stamp.pins root c.virtual).card ≤ opt.1^8)
    (g : chosen m l.1 ∩ window m c b = J₁ ∩ window m c b)
    (v₀ : chosen m v.2.1 ∩ window m c b = J₂ ∩ window m c b)
    (before : Completed A₂ J₁ (chosen r l.2))
    (after₀ : Completed A₂ J₂ (chosen r v.2.2))
    (sub : chosen r v.2.2 ⊆ chosen r l.2)
    (entry : mismatch J₁ Z (E₀ ∩ window m c b) < opt.1^8)
    (exit₀ : mismatch J₂ Z (E₀ ∩ window m c b) < opt.1^8)
    (drop : (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8) :
    Quiet c root t₁ r l v.2 (opt.1^8) Z (E₀ ∩ window m c b) (V₀ ∩ window m c b) :=
  ⟨h.shown_cover cover,pins,(window_same g E₀ Z).trans_lt entry,
    (window_same v₀ E₀ Z).trans_lt exit₀,
    (window_mismatch g v₀ V₀).trans (ctl _ _ _ _ before after₀ sub),drop⟩

/-! The same fixed book can be used at each command of an exposed period. -/
section

structure Library (u M : ℕ) (c : Stock F) (s : Restitch.Slim.Start F) : Prop where
  fits : Restitch.Slim.Fits s
  pages : c.2.2.2.2 = oldBook s
  book : Restitch.Slim.bookCost s.1 ≤ 499*(u:ℝ)^12*M*(logFactor M:ℝ)^2
  tariff : Restitch.Slim.tariff s.1 ≤ 17*logFactor M

variable {d₀ : Restitch.Slim.Start F}

namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)
include service₀

theorem rated (lim : Limits δ K₀ opt.1 n N N₀ d H r)
    (de : 0 < δ) (kp : 32 ≤ k₀) (g : 12*k₀ ≤ K₀)
    (lib : Library opt.1 N₀ c d₀)
    (quiet : InMiddle opt → j₀ = 0 → (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8 →
      machine.InTime (start c x₀ d r l b.2.2 opt) K₀ N₀ 14) :
    Rated machine (start c x₀ d r l b.2.2 opt) d₀ K₀ N₀ j₀ := by
  have x := service₀.source.request.legal service₀.source.display.lit
  have p : 0 < opt.1 := pos_scale (x:=Packing.dispatch (order (start c x₀ d r l b.2.2 opt)))
    x.pos x.rows
  obtain ⟨o,ord,y,u⟩ := service₀.choose_rate lim p de kp g quiet
  exact ⟨o,service₀.source.quote lim de ord ⟨lib.fits,lib.pages⟩ y lib.book lib.tariff,u⟩

end Served

end

end NR53.Branched.Rescan.Period.Stock
