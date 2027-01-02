import NR15.Rebase.Supply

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
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (Gate.rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
open Panel
namespace Rebase
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}

variable {M q σ K : ℕ} {φ ψ : ℝ} {payload : Payload F}
variable {pages pages' : Mem (Page F)}
variable {b₁ : Board} {D₀ : Factors F} {j₀ : ℕ}
variable {a₀₀ : Meter} {rep : Horizon.Report F} {ζ ρ μ ν : ℕ}
variable {d₁ : Split} {w₀₀ : Mem ℕ}
variable {h₁ : Horizon.Frame u b c D D' t a₀₀}
variable {z₀ : ℕ × ℕ × ℕ} {d₂ : Split} {ξ χ₀ : ℝ}
variable {p₁ : Style} {s₁ s₂ : Shelf F}
variable {c₀ : Board} {D₁ : Factors F}

/-- The short case never has to materialize either of the pivot tables. -/
def choose (k : ℕ) (δ : ℝ) : Row (Feed F) (Shelf F) :=
  fun x s T => 1 ≤ T ∧ if what x.1.1.1 then reset k δ x.1.1.1 s T else send k δ x s T

theorem bill_choose (k : ℕ) (e : 0 < δ) : Bill F (choose (F:=F) k δ) := by
  have h : Bill F (fun x : Feed F => reset k δ x.1.1.1) := by
    apply Bill.uniform
    intro I a y T r
    exact Paid.input.fst.fst.fst.seq ((bill_reset k e).paid r)
  refine Bill.by_flag (fun x => what x.1.1.1) (by circuit) h (bill_send k e) ?_
  intro x y T v
  exact ⟨v.1,fun g => by simpa only [ite_eq_left g] using v.2,
    fun g => by simpa only [ite_eq_right g] using v.2⟩

def fee (u : Spec) (p : Style) (D D' : Factors F) (φ ψ ξ : ℝ) (n h : ℕ) :=
  if low p then basic u φ else update u D D' φ ψ ξ n h

theorem Quote.advancePaid (z : Quote u p₁ D' k δ M q K φ ψ ξ)
    (g₁ : Horizon.Frame u b₀ b D₀ D t a₀₀) (g₂ : Census.Measured b₀ b t a₀₀)
    (q₁ : Horizon.Useful u b₀ b D₀ D t a₀₀ P i rep m)
    (v : Stocked u p₁ M q b₀ D₀ a.2 s₁) (y₀ : Archive b₀ D₀ a)
    (h : Moves (Horizon.current b rep) D c D' x y P E B Y) (g : Swapped c E s₀)
    (a₂ : Fit (tall u) (short u) c) (e₂ : (blackSites c).card ≤ short u)
    (e₃ : low p₁ ≠ true → P.card ≤ K) :
    let w := ceiling c s₀ rep.2.2.1
    ∃ s T, choose k δ (feed u p₁ s₁ b₀ b D c D' w s₀ Y a₀₀ t rep) s T ∧
      Facing u p₁ M q c D' w s ∧
      T + funds u ψ ξ s ≤ funds u ψ ξ s₁ +
        fee u p₁ D D' φ ψ ξ (Horizon.aim u a₀₀ t i) P.card := by
  dsimp only
  let w := ceiling c s₀ rep.2.2.1
  let f := feed u p₁ s₁ b₀ b D c D' w s₀ Y a₀₀ t rep
  have l : what f.1.1.1 = low p₁ := rfl
  by_cases e : low p₁ = true
  · obtain ⟨s,r,b₁,b₂⟩ := z.paid (r:=0) a₂ e₂ h.firm (h.upper_bound q₁.target.live q₁.tips g)
      (fun h => (h e).elim) ψ
    rw [roomCost,Nat.cast_zero,mul_zero,zero_mul,add_zero] at r
    refine ⟨s,_,⟨le_trans (le_add_of_nonneg_left (by positivity)) r.1,?_⟩,b₁,?_⟩
    · rw [ite_eq_left (l.trans e)];exact r
    rw [fee,ite_eq_left e,b₂,add_zero]
    exact le_add_of_nonneg_left (funds_nonneg _ _ z.rows z.unit)
  obtain ⟨s,T,r,b₁,b₂⟩ := z.provide g₁ g₂ q₁ v y₀ h g a₂ e₂ (e₃ e)
  refine ⟨s,T,⟨le_trans (le_add_of_nonneg_left (by positivity)) r.1,?_⟩,b₁,?_⟩
  · rw [ite_eq_right (mt l.symm.trans e)];exact r
  rw [fee,ite_eq_right e];exact b₂

end Rebase
end NR15.Gate
