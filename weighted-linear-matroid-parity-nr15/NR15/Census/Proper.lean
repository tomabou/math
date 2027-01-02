import NR15.Census.Measure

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
open Panel
namespace Census
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}

theorem small_fee (w : Horizon.Useful u b c D D' t a₀₀ P i rep m)
    {x₁ : Board → ℕ}
    (h : ∀ j ≤ tests t+1, x₁ (Horizon.part b c a₀₀ j) ≤ Horizon.credit u a₀₀ j) :
    x₁ (crop c rep.2.1.1) ≤ fee (scan u b a₀₀ rep.2.1.1 (tests t)) := by
  apply le_search
  · obtain ⟨j,y,v,_⟩ := w.reading
    rw [v]
    refine (h _ y).trans ?_
    change Horizon.credit u a₀₀ j ≤ Horizon.space u
    unfold Horizon.credit;split
    · exact Nat.zero_le _
    exact min_le_right ..
  intro j y e
  change j < tests t+2 at y
  change Horizon.cutAt b a₀₀ j = rep.2.1.1 at e
  rw [← e]
  exact h _ (by omega)

def ticket (u : Spec) (b : Board) (a : Meter) (t : Tape) (q : Horizon.Report F) :=
  fee (scan u b a q.2.1.1 (tests t))

theorem enough (w : Horizon.Useful u b c D D' t a₀₀ P i rep m) :
    ticket u b a₀₀ t rep ≤ Horizon.aim u a₀₀ t i := by
  obtain ⟨j,y,v,e⟩ := w.reading
  exact (charge_le y v).trans e

theorem proper (g : Horizon.Frame u b c D D' t a₀₀) (v : Measured b c t a₀₀)
    (w : Horizon.Useful u b c D D' t a₀₀ P i rep m) :
    Added (tall u) (short u) (extent b) (ticket u b a₀₀ t rep) (Horizon.current c rep) := by
  have r := small_fee w (x₁:=fun c => widthPay u c (extent b)) (fun _ h => width_le g v h)
  have f := small_fee w (x₁:=fun c => New.stock u c (extent b))
    fun _ h => le_trans (Nat.le_add_right ..) (g.due h)
  have a₁ : newRows (Horizon.current c rep) (extent b) ⊆ newRows (crop c rep.2.1.1) (extent b) :=
    fun _ y => mem_filter.mpr ⟨w.found.settled.mem (mem_filter.mp y).1,(mem_filter.mp y).2⟩
  have a₂ : New.arrivals (Horizon.current c rep) (extent b) ⊆
      New.arrivals (crop c rep.2.1.1) (extent b) := by
    unfold Horizon.current New.arrivals
    rw [w.shape.firm.remaining w.found.settled]
    exact fun _ y => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp y).1).1,(mem_filter.mp y).2⟩
  refine ⟨le_trans (Nat.mul_le_mul_right _ (card_le_card a₁)) ((Nat.le_add_right ..).trans r),
    le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) ((Nat.le_add_left ..).trans r),
    le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) ((Nat.le_add_left ..).trans f)⟩
  · exact fun _ y => mem_dark.mpr ⟨a₁ (mem_dark.mp y).1,(mem_dark.mp y).2⟩
  exact fun _ y => mem_dark.mpr ⟨a₂ (mem_dark.mp y).1,(mem_dark.mp y).2⟩

end Census
end NR15.Gate
