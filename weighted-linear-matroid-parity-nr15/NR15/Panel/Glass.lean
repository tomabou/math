import NR15.Panel.Pay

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

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}

/-- Even on malformed data the sensor loops at most σ times. -/
abbrev Glass (F : Type) := ℕ × Mem ℕ × Mem (Page F)
def clip (σ : ℕ) (a : Page F) : Page F := ((min (len a) σ,a.1.2),a.2)
def chosenPage (z : Glass F) (i : ℕ) := clip z.1 (z.2.2 (z.2.1 i))

def sensor (F : Type) [Field F] [DecidableEq F] : Sensor F (Glass F) where
  value := fun z j i => cell (chosenPage z j) j i
  width := Prod.fst
  cell := by
    let f := fun z : Glass F × ℕ × ℕ => (chosenPage z.1 z.2.1,z.2)
    have p : Fixed F f := by unfold f;circuit
    exact (Quick.fixed (fun z => z.1.1) p).after quick_cell fun _ => min_le_right .. 

def before (z : (Split × ℕ) × ℕ) := decide (bar z.1.1 z.2 ≤ z.1.2)
def block (d : Split) (i : ℕ) := seek before (d,i) d.1 - 1
def glass (σ : ℕ) (b : Board) (d : Split) (p : Mem (Page F)) : Glass F :=
  (σ,tab 0 (extent b) (block d),p)

theorem block_eq (h : Division b d) (l : j < d.1) (x₁ : bar d j ≤ i)
    (x₂ : i < bar d (j+1)) : block d i = j := by
  have y := seek_spec before (d,i) d.1
  have t₁ := y.2 j l (decide_eq_true x₁)
  have t₂ := y.1 (lt_of_le_of_lt (Nat.zero_le _) t₁)
  have t₃ := seek_le before (d,i) d.1
  unfold block
  have t₄ : bar d (seek before (d,i) d.1-1) ≤ i := of_decide_eq_true t₂
  exact le_antisymm (le_of_not_gt fun e =>
    x₂.not_ge ((h.mono e (by omega)).trans t₄)) (by omega)

theorem Kept.diagonal (v₁ : Kept σ b D d pages) (h : Division b d) :
    Diagonal b D d ((sensor F).value (glass σ b d pages)) := by
  intro j l i e k g r
  obtain ⟨i₁,i₂,i₃⟩ := mem_pane.mp e
  obtain ⟨k₁,k₂,_⟩ := mem_pane.mp g
  have e₁ : i ∈ cols b := col.mpr ⟨i₁,(h.low l.le).trans i₂⟩
  have e₂ : chosenPage (glass σ b d pages) i = pages j := by
    dsimp only [chosenPage,glass]
    rw [tab_in _ _ (row.mp i₁).1,block_eq h l i₂ i₃,clip,
      min_eq_left (v₁ j l).1.2]
    try rfl
  change cell (chosenPage (glass σ b d pages) i) i k = _
  rw [e₂]
  exact (v₁ j l).2 _ ⟨e₁,i₂,i₃⟩ _ k₁ k₂ r

end Panel
end NR15.Gate
