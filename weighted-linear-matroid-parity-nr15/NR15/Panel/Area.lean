import NR15.Panel.Refresh

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}


def black (b : Board) (w : Mem ℕ) (lo hi : ℕ) :=
  dark (sights b w lo hi) (ink b)
def outputs (b : Board) (lo hi : ℕ) := pane (rows b) lo hi
def heavy (b : Board) (lo hi : ℕ) := dark (outputs b lo hi) (hue b)

structure Within (N Q : ℕ) (b : Board) (w : Mem ℕ) (lo hi : ℕ) : Prop where
  all : (outputs b lo hi).card ≤ N
  row : (heavy b lo hi).card ≤ Q
  col : (black b w lo hi).card ≤ Q

theorem Within.mono (z : Within N Q b w lo hi) (v : N ≤ n) (u₁ : Q ≤ m) :
    Within n m b w lo hi := ⟨z.all.trans v,z.row.trans u₁,z.col.trans u₁⟩

theorem circles (h : Fit N Q b) (g : (blackSites b).card ≤ Q) (w : Mem ℕ) (lo hi : ℕ) :
    Within N Q b w lo hi := by
  have a₁ : outputs b lo hi ⊆ rows b := fun _ y => (mem_pane.mp y).1
  have y : rows b ⊆ range (extent b) := filter_subset ..
  refine ⟨le_trans (card_le_card (a₁.trans y)) ((card_range _).le.trans h.bound),
    le_trans (card_le_card ?_) h.black,le_trans (card_le_card ?_) g⟩
  · intro j h;exact mem_dark.mpr ⟨a₁ (mem_dark.mp h).1,(mem_dark.mp h).2⟩
  intro j h;exact mem_dark.mpr ⟨(sight.mp (mem_dark.mp h).1).1,(mem_dark.mp h).2⟩

theorem Within.prices (h : Within N Q b w lo hi) (β : Bool) :
    (side (panel b lo hi) β).1 ≤ spanAt N Q β ∧
    Gather.rates (request b w lo hi) β ≤ spanAt Q N β := by
  rw [← (displayed ..).card]
  refine ⟨?_,le_trans requests ?_⟩
  · cases β
    · refine le_trans (card_le_card ?_) h.row
      intro i g
      obtain ⟨t₀,e⟩ := in_region.mp g
      exact mem_dark.mpr ⟨t₀,e.resolve_left Bool.false_ne_true⟩
    exact le_trans (card_le_card (fun _ h => (in_region.mp h).1)) h.all
  cases β
  · refine le_trans (card_le_card ?_) h.all
    intro i g;obtain ⟨e,f,p₁,_⟩ := sight.mp g
    exact mem_pane.mpr ⟨Gate.sub b (sites_col e),f,p₁⟩
  exact h.col

def FlatPrice (d : WP.Batch.Dims) (δ : ℝ) (k : ℕ) (N Q : ℕ) (τ : ℝ) :=
  ∀ β n m, n ≤ spanAt N Q β → m ≤ spanAt Q N β → Gather.Charge δ k d n m τ

theorem perform_ok (kr : WP.Batch.Kernel F X) (g : Within N Q b w lo hi)
    (h : FlatPrice dr.1 δ k N Q τ) (e : (extent b:ℝ)+1 ≤ τ) :
    perform kr k δ (material b w lo hi,dr) (blank b (taken kr dr b w lo hi)) τ :=
  ⟨e,⟨le_trans (le_add_of_nonneg_left (by positivity)) e,le_trans
    (le_add_of_nonneg_right zero_le_one) e,
      fun β => h β _ _ (g.prices β).1 (g.prices β).2⟩,rfl⟩

end Panel
end NR15.Gate
