import NR15.Rebase.Start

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

def roomCost (u : Spec) (r : ℕ) (ξ : ℝ) := scale u * (r:ℝ) * ξ

theorem Rebuild.paid (v : Rebuild u p₁ D k δ M q φ ξ)
    (h : Fit (tall u) (short u) b) (f : (blackSites b).card ≤ short u)
    (p : Firm b D) (z : upper b D w)
    (e : low p₁ ≠ true → tall u * short u ≤ scale u * r) (ψ : ℝ) :
    ∃ s, reset k δ (offer u p₁ b D w) s (basic u φ + roomCost u r ξ) ∧
      Facing u p₁ M q b D w s ∧ funds u ψ ξ s = 0 := by
  have x₁ := covers h v.size.pos v.rate
  have x₂ : 0 ≤ roomCost u r ξ := mul_nonneg (by positivity) v.unit
  have x₃ := x₁.trans (le_add_of_nonneg_right x₂)
  have x₄ : 1 ≤ basic u φ := (le_add_of_nonneg_left (by positivity)).trans x₁
  have e₁ : (extent b:ℝ) ≤ tall u := by exact_mod_cast h.bound
  by_cases y₀ : low p₁ = true
  · obtain ⟨a,h₁,t₁,e₂⟩ := scatter p z (Census.sliced v.size w b)
      (show (extent b:ℝ)+1 ≤ φ by linarith [v.rate]) (v.light y₀) (cap p₁) ψ
    refine ⟨shelf 0 (Census.balanced u b) a,
      ⟨x₃,basic u φ,a,⟨x₄,?_⟩,le_add_of_nonneg_right x₂,rfl⟩,
      ⟨rebalance v.size h f w _,t₁⟩,?_⟩
    · rw [ite_eq_left (show what (offer u p₁ b D w) = true from y₀)]
      exact ⟨x₁,h₁⟩
    simp only [funds,shelf,cuts,counter,e₂,Nat.cast_zero,mul_zero,zero_mul,add_zero]
  let a := create p₁.2 b D w (sources b) (extent b)
  let s := shelf 0 (Census.balanced u b) (repeated u a)
  have e₂ := (add_le_add_left e₁ 1).trans (v.full y₀).1
  have e₃ : rebuild u ξ ≤ roomCost u r ξ := by
    unfold roomCost rebuild
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e y₀) v.unit
  refine ⟨s,⟨x₃,rebuild u ξ,repeated u a,⟨(le_add_of_nonneg_left (by positivity)).trans e₂,
    ?_⟩,e₃.trans (le_add_of_nonneg_left (zero_le_one.trans x₄)),rfl⟩,
    ⟨rebalance v.size h f w _,global p z p₁.2 (Census.divides h f v.size.pos) (cap p₁) u⟩,?_⟩
  · rw [ite_eq_right (show what (offer u p₁ b D w) ≠ true from y₀)]
    exact ⟨a,read (circles h f w _ _) (v.full y₀).2 e₂,rfl⟩
  have y₁ : len a = 0 := rfl
  simp only [s,funds,shelf,cuts,counter,at_start u a _ y₁,Nat.cast_zero,mul_zero,zero_mul,add_zero]

end Rebase
end NR15.Gate
