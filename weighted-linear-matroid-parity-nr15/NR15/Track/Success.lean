import NR15.Track.Polish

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
open Rebase
namespace Track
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
variable {rep₁ : Horizon.Report F} {z : Alight.Result}
variable {kit : Kit} {level : Level} {cache cache' : Cache F}
  {pos : 0 < δ}

def succeeding (l : Kit) (a : Level) (D D' : Factors F) (P : Finset ℕ) (n : ℕ) :=
  Rebase.fee (plan l) (mode l) D D' a.φ a.ψ a.ξ n P.card +
    service l a.τ + 2 * overhead (plan l)

theorem Running.success (v : Running kit level b₀ D₀ cache)
    (e : Context kit level) (p : Tariff kit level D' k δ)
    (g₁ : Horizon.Frame (plan kit) b₀ b D₀ D t a₀₀) (g₂ : Census.Measured b₀ b t a₀₀)
    (q₁ : Horizon.Useful (plan kit) b₀ b D₀ D t a₀₀ P (j+1) rep m)
    (h : Horizon.route b D t P rep j c D' E B Y) (g : Swapped c E s₀)
    (a₂ : Fit (tall (plan kit)) (short (plan kit)) c)
    (e₂ : (blackSites c).card ≤ short (plan kit))
    (e₃ : low (mode kit) ≠ true → P.card ≤ level.K) :
    ∃ o T, transfer k δ (delta (request kit b₀ cache b D t a₀₀) rep c D' s₀ Y) o T ∧
      Settled c D' o.1 ∧ Running kit level (keep c o.1) D' o.2 ∧
      T + potential kit level (keep c o.1) D' o.2 ≤ escrow kit level cache m +
        succeeding kit level D D' P (Horizon.aim (plan kit) a₀₀ t (j+1)) := by
  let x := delta (request kit b₀ cache b D t a₀₀) rep c D' s₀ Y
  let w := ceiling c s₀ rep.2.2.1
  have mv : Moves (Horizon.current b rep) D c D' (leftOf (Horizon.current b rep) D t j)
      (rightOf (Horizon.current b rep) D t j) P E B Y := h
  obtain ⟨s,T,r,y,b₁⟩ := p.quote.advancePaid g₁ g₂ q₁ v.store v.tag mv g a₂ e₂ e₃
  have u₁ := mv.upper_bound q₁.target.live q₁.tips g
  obtain ⟨z,w₁,d₀⟩ := e.live y a₂ e₂ mv.firm u₁ normal_ceiling p.quoted
  obtain ⟨a,h₁⟩ := q₁.after j rfl c D' E B Y h s₀ g (fees kit) e.n e.q a₂ z w₁
  have t₁ := e.closing (D:=D') (w:=w) (c:=keep c z.1)
    (a:=Horizon.renew (plan kit) rep c z) a₂ e₂ y.amount h₁
  refine ⟨(z.1,(Horizon.renew (plan kit) rep c z,s)),_,
    commit (a₄:=x) (w:=w) (D:=D') y a₂ rfl r d₀,w₁.live,
    ⟨a,y.trim mv.firm u₁ w₁,a₂.trim w₁.live,kept_black mv.firm w₁.live e₂⟩,?_⟩
  dsimp only [potential,reserve,escrow,succeeding,w] at *
  linarith only [t₁,b₁]

end Track
end NR15.Gate
