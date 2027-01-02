import NR15.Track.Init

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

def initialCost (u : Spec) (τ : ℝ) :=
  Horizon.pledge u τ (Horizon.baseline u + 14*tall u*short u) +
    (↑((Census.segments u+1)*(tall u+1)):ℝ)+1

theorem value_le (h : Fit (tall u) (short u) b) (a₄ : 0 < short u)
    (g : (blackSites b).card ≤ short u) (D : Factors F) :
    Horizon.value u b D (marks b) ≤ 9*tall u*short u := by
  have r : Horizon.rent u b (marks b) ≤ 4*tall u*short u := by
    change 2*((sites b).card * short u + (blackSites b).card * tall u) ≤ _
    linarith only [Nat.mul_le_mul_right (short u) (sites_le h),Nat.mul_le_mul_right (tall u) g]
  unfold Horizon.value
  linarith only [r,bank_le (D:=D) h a₄ g]

theorem stock_le (h : New.Accurate u b D) (n : ℕ) : New.stock u b n ≤ 5*tall u*short u := by
  have l : (New.arrivals b n).card ≤ tall u :=
    (card_le_card (filter_subset ..)).trans (sites_le h.fit)
  have w₁ : (dark (New.arrivals b n) (ink b)).card ≤ short u :=
    le_trans (card_le_card (fun _ r => mem_dark.mpr
      ⟨(mem_filter.mp (mem_dark.mp r).1).1,(mem_dark.mp r).2⟩)) h.sites
  unfold New.stock worth
  linarith only [Nat.mul_le_mul_right (short u) l,Nat.mul_le_mul_right (tall u) w₁]

theorem owned (h : New.Accurate (plan kit) b D) (e : Context kit level)
    (g : Complete b D z) :
    let s := (born (plan kit) b (New.vectors (plan kit) b D (sources b),z)).2
    Running kit level (keep b z.1) D s ∧ reserve kit level s = 0 := by
  have y := h.fit.trim g.live
  have l := kept_black h.firm g.live h.sites
  let u := plan kit
  let c := keep b z.1
  let d := Census.balanced u c
  let a := blank b (New.vectors u b D (sources b))
  have r : Good (cap (mode kit)) a := ⟨fun _ => le_rfl,Nat.zero_le _⟩
  refine ⟨⟨RawAdds.initial h.firm g,⟨rebalance e.size y l z.2 _,?_⟩,y,l⟩,?_⟩
  · exact fun _ _ => ⟨r,fun j t i v _ _ => initialized h g.live j t.1 i v⟩
  change deposit level.ψ d (repeated u a) + (scale u * ((0:ℕ):ℝ)) * level.ξ = 0
  rw [at_start u a d (by rfl),Nat.cast_zero,mul_zero,zero_mul,add_zero]

end Track
end NR15.Gate
