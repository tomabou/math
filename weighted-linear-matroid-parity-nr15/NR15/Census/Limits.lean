import NR15.Census.Borders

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

theorem profile_mass (u : Spec) (b : Board) :
    mass (profile u b) (extent b) =
      extent b * short u + (blackRows b).card * tall u + (blackSites b).card * tall u := by
  have h : (range (extent b)).filter (fun i => shadow b i = true) = blackRows b := by
    ext i;simp only [mem_filter,mem_range,shadow,Bool.and_eq_true,blackRows,mem_dark,row,and_assoc]
  have x : (range (extent b)).filter (fun i => (Alight.chosen b i && ink b i) = true) =
      blackSites b := by
    ext i;simp only [mem_filter,mem_range,Bool.and_eq_true,Alight.chosen_iff,blackSites,mem_dark]
    exact ⟨And.right,fun h => ⟨in_sites h.1,h⟩⟩
  dsimp only [mass,partCost,profile]
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_range,←sum_filter,
    ←sum_filter,h,x,sum_const,sum_const,smul_eq_mul,smul_eq_mul]

theorem total_mass (a₄ : Fit (tall u) (short u) b) (f : (blackSites b).card ≤ short u) :
    mass (profile u b) (extent b) ≤ 3 * weight (profile u b) := by
  rw [profile_mass]
  change _ ≤ 3*(tall u * short u)
  have h : (blackRows b).card ≤ short u := a₄.black
  linarith only [Nat.mul_le_mul_right (short u) a₄.bound,
    Nat.mul_le_mul_right (tall u) h,Nat.mul_le_mul_right (tall u) f]

theorem first (b : Board) (u : Spec) : cut (profile u b) 0 = sources b := by
  have y := (seek_spec test (profile u b,0) (extent b)).1
  have e : crossing (profile u b) 0 = 0 := by
    by_contra! h
    have t := y (Nat.pos_of_ne_zero h)
    simp [test] at t
  rw [cut,e,max_eq_left (Nat.zero_le _)];rfl

theorem last (a₄ : Fit (tall u) (short u) b) (f : (blackSites b).card ≤ short u)
    (p₁ : 0 < short u) : cut (profile u b) (segments u) = extent b := by
  have v := total_mass a₄ f
  have p₂ := p₁.trans_le a₄.short
  have p₃ : 0 < weight (profile u b) := Nat.mul_pos p₂ p₁
  apply le_antisymm (max_le a₄.sub (seek_le ..))
  by_contra! t₁
  have e := (passed (z:=profile u b) (j:=segments u) t₁ (le_max_left ..)).not.mp
    (lt_irrefl _)
  have h := Nat.mul_le_mul_left (scale u) ((mass_le (profile u b) t₁.le).trans v)
  change ¬ scale u * _ < (3*scale u+1)*weight (profile u b) at e
  exact e (by linarith only [h,p₃])

theorem divides (a₄ : Fit (tall u) (short u) b) (f : (blackSites b).card ≤ short u)
    (p₁ : 0 < short u) : Division b (balanced u b) := by
  unfold balanced
  refine ⟨(edge _ (Nat.zero_le _)).trans (first ..),
    (edge _ le_rfl).trans (last a₄ f p₁),?_⟩
  intro j l
  exact (edge _ l.le).le.trans ((ordered _ (Nat.le_succ j)).trans (edge _ l).ge)

end Census
end NR15.Gate
