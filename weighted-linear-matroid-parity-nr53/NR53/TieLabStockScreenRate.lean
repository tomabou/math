import NR53.TieLabStockStepSignals

/-! The same entry mask suffices for deciding whether the middle search is quiet. -/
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
variable {J₀ V₀ V₁ : Selection m} {j₀ : ℕ}
variable {sig : Ticket} {d₀ : Restitch.Slim.Start F} {marks ids : Mem Bool}

section

def Screen (c : Stock F) (b : Addr) (root : Fin n → Fin n) (A : Mat F r m)
    (l y : Answer) (u : ℕ) (E J K : Selection m) :=
  Completed A J (chosen r l.2) ∧
    chosen m l.1 ∩ window m c b = J ∩ window m c b ∧
    chosen m y.1 ∩ window m c b = K ∩ window m c b ∧
    (Stamp.pins root c.virtual).card ≤ u^8 ∧
    ∃ P V₀, E = P ∩ window m c b ∧ (∀ k, k ∈ P ∨ k ∈ V₀) ∧ Controlled A V₀

namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)
include service₀

variable (log₀ : SearchStep k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2) J₂
  (chosen r v.2.2) (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) sig)
  (scr : InMiddle opt → (chosen r v.2.2).card < (chosen r l.2).card →
    Screen c b root A₂ l v.2 opt.1 E₀ J₁ J₂)
include log₀ scr

theorem screened_quiet
    (mid : InMiddle opt)
    (go : (chosen r v.2.2).card < (chosen r l.2).card)
    (clean : sig.2.1 = false)
    (drop : (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8) :
    ∃ V₀, Quiet c root t₁ r l v.2 (opt.1^8) Z E₀ V₀ := by
  obtain ⟨before,entry,exit₀,pins,P,V₀,key,cover,ctl⟩ := scr mid go
  subst E₀
  exact ⟨_,service₀.quiet_at cover ctl pins before entry exit₀ (log₀.leg mid.2.1)
    (log₀.clean mid.2.1 clean) drop⟩

end Served

end

/-! Bill all branches using the actual observation bit, even if no singleton is deleted. -/
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

section

include service₀

variable (log₀ : SearchStep k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2) J₂
  (chosen r v.2.2) (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) sig)
  (scr : InMiddle opt → (chosen r v.2.2).card < (chosen r l.2).card →
    Screen c b root A₂ l v.2 opt.1 E₀ J₁ J₂)
include log₀ scr

theorem logged_rate (lim : Limits δ K₀ opt.1 n N N₀ d H r)
    (de : 0 < δ) (kp : 32 ≤ k₀) (g : 12*k₀ ≤ K₀)
    (lib : Library opt.1 N₀ c d₀) :
    Rated machine (start c x₀ d r l b.2.2 opt) d₀ K₀ N₀ (surcharge sig) := by
  refine service₀.rated lim de kp g lib ?_
  intro mid z drop
  have clean : sig.2.1 = false := by simpa [surcharge] using z
  have h := service₀.source
  have x := h.request.legal h.display.lit
  have p : 0 < opt.1 := pos_scale (x:=Packing.dispatch (order (start c x₀ d r l b.2.2 opt)))
    x.pos x.rows
  by_cases go : (chosen r v.2.2).card < (chosen r l.2).card
  · obtain ⟨V₀,q⟩ := service₀.screened_quiet log₀ scr mid go clean drop
    exact service₀.narrow_at (log₀.leg mid.2.1) (log₀.clean mid.2.1 clean) q lim p de kp g
  exact service₀.idle_narrow go lim p de

end

/-! A costly middle flip either triggers an observation or deletes at least a threshold of singletons. -/
section

include service₀

variable (log₀ : SearchStep k₀ opt.1 opt.2.1 A₂ cost D₂ Z E₀ J₁ (chosen r l.2) J₂
  (chosen r v.2.2) (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) sig)
  (scr : InMiddle opt → (chosen r v.2.2).card < (chosen r l.2).card →
    Screen c b root A₂ l v.2 opt.1 E₀ J₁ J₂)
include log₀ scr

theorem logged_short (mid : InMiddle opt)
    (go : (chosen r v.2.2).card < (chosen r l.2).card)
    (clean : sig.2.1 = false)
    (drop : (chosen r l.2).card - (chosen r v.2.2).card < opt.1^8) :
    (cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l v).short = true := by
  obtain ⟨_,q⟩ := service₀.screened_quiet log₀ scr mid go clean drop
  exact service₀.quick q

theorem logged_long (mid : InMiddle opt)
    (go : (chosen r v.2.2).card < (chosen r l.2).card)
    (wide : (cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l v).short = false) :
    sig.2.1 = true ∨ opt.1^8 ≤ (chosen r l.2).card - (chosen r v.2.2).card := by
  by_cases a : sig.2.1 = true
  · exact .inl a
  exact .inr (not_lt.mp fun h => Bool.false_ne_true (wide.symm.trans
    (service₀.logged_short log₀ scr mid go (Bool.eq_false_iff.mpr a) h)))

end

end Served

end

/-! The actual observation bit implements the conditional update of marks in the interval accounts. -/
section
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F]
  {k u N r p h j : ℕ} {δ : ℝ} {z : Request F}
  {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : NR53.Counts} {x y : List (Request F)} {K : Selection p}
variable {t i j₀ L z₀ : ℕ} {d : Bool} {sig : Ticket}
  {l v : Answer} {a : Settings} {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}

section

namespace SearchStep
variable (v₀ : SearchStep k u t A (markedCost c X.marks) X.dual X.marks E J I₀ K I₁ z sig)
include v₀

end SearchStep

end

/-! Settle a single ordinary step from the number of marks changed by that very step. -/
namespace SearchStep
variable (v₀ : SearchStep k u t A (markedCost c X.marks) X.dual X.marks E J I₀ K I₁ z sig)

include v₀

end SearchStep

end

end NR53.Branched.Rescan.Period.Stock
