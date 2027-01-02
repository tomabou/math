import NR15.Track.Release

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

theorem Context.live (e : Context kit level)
    (p : Facing (plan kit) (mode kit) level.M level.q b D w s₁)
    (f : Fit (tall (plan kit)) (short (plan kit)) b)
    (g : (blackSites b).card ≤ short (plan kit)) (x : Firm b D)
    (h : upper b D w) (r : Normal b w)
    (a : Quoted (fees kit) D δ k level.τ) :
    ∃ z, Complete b D z ∧ compute (sensor F) δ k
      ((fees kit,b),(D,Rebase.probe (mode kit) b s₁),w,cuts s₁) z
      (costAll (fees kit) b D w (cuts s₁) level.τ) := by
  have q₁ : Alight.Close (baseN (fees kit)) (baseQ (fees kit)) (heap (fees kit)) b D w := by
    rw [e.n,e.q,e.height];exact ⟨f,g,x,h,e.size.pos,e.large⟩
  have v : Works (fees kit) b D w δ k level.τ (sensor F) (Rebase.probe (mode kit) b s₁) :=
    ⟨q₁,r,a,e.len⟩
  exact v.verify p.cut p.strip

theorem commit {a₄ : Delta F}
    (p : Facing (plan kit) (mode kit) level.M level.q (target a₄) D w s₁)
    (f : Fit (tall (plan kit)) (short (plan kit)) (target a₄))
    (e : a₄.1.1.1.1 = kit)
    (v : Rebase.choose k δ (input a₄) s₁ τ)
    (r : compute (sensor F) δ k (task (a₄,s₁)) z θ) :
    transfer k δ a₄ (z.1,pass (a₄,s₁,z)) (τ+θ+2*overhead (plan kit)) := by
  obtain ⟨h₁,h₂⟩ := Facing_bounds p f a₄ rfl e
  have v₁ := v.1
  have r₁ : 1 ≤ θ := (le_add_of_nonneg_left (by positivity)).trans r.1
  have r₂ : 0 ≤ (overhead (plan kit):ℝ) := by positivity
  have g₁ : (close a₄:ℝ)+1 ≤ overhead (plan kit) := by exact_mod_cast h₁
  have g₂ : (lift (a₄,s₁):ℝ)+1 ≤ 2*overhead (plan kit) := by exact_mod_cast h₂
  exact ⟨by linarith only [v₁,r₁,r₂,g₁],s₁,τ,v,by linarith only [r₁,r₂],
    by linarith only [v₁,r₁,g₂],z,θ,r,by linarith only [v₁,r₂],rfl⟩

end Track
end NR15.Gate
