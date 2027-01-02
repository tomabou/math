import NR15.Track.First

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

theorem launch_bound (h : New.Accurate u b D) (f : Rates u D δ k τ)
    (z : Complete b D q₀) :
    (Census.time u b : ℝ) + 1 + New.toll u b D (sources b) τ +
      Horizon.capital u τ (keep b q₀.1) D (marks (keep b q₀.1),q₀.2) ≤ initialCost u τ := by
  let c := keep b q₀.1
  have p : 0 < short u := f.frame.scale.trans_le f.frame.small
  have y := value_le (h.fit.trim z.live) p (kept_black h.firm z.live h.sites) D
  have m := stock_le h (sources b)
  have m₁ : Horizon.baseline u + New.stock u b (sources b) + Horizon.value u c D (marks c) ≤
      Horizon.baseline u + 14*tall u*short u := by
    dsimp only [c];linarith only [y,m]
  have t₁ : (Census.time u b:ℝ) ≤ (↑((Census.segments u+1)*(tall u+1)):ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add_right h.fit.bound _))
  have v := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr m₁)
    (Horizon.cash_nonneg u f.frame.one)
  dsimp only [initialCost,Horizon.capital,Horizon.pledge]
  dsimp only [c] at v
  rw [Nat.cast_add (Horizon.baseline u + _)] at v
  linarith only [v,t₁,Horizon.fresh_le h f (sources b)]

theorem Context.launch (e : Context kit level) (h : New.Accurate (plan kit) b D)
    (f : Rates (plan kit) D δ k level.τ) :
    ∃ o T, init k δ (seed kit b D) o T ∧ Settled b D o.1 ∧
      Running kit level (keep b o.1) D o.2 ∧
      T + potential kit level (keep b o.1) D o.2 ≤ initialCost (plan kit) level.τ := by
  have p : Passed b D (sources b) Sponsor.blank :=
    fun i v z => (z.not_ge (col.mp (sites_col v)).2).elim
  obtain ⟨z,y,r⟩ := h.run f le_rfl h.fit.sub p
  obtain ⟨h₁,h₂⟩ := owned h e y
  let u := plan kit
  let t := New.toll u b D (sources b) level.τ
  have g : 0 ≤ t := le_trans (by positivity) r.1
  refine ⟨born u b (New.vectors u b D (sources b),z),(Census.time u b:ℝ)+1+t,
    ⟨le_add_of_nonneg_right g,_,_,r,le_add_of_nonneg_left (by positivity),rfl⟩,
    y.live,h₁,?_⟩
  dsimp only [u,potential]
  rw [h₂,add_zero]
  exact launch_bound h f y

end Track
end NR15.Gate
