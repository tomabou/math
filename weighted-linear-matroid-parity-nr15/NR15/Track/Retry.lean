import NR15.Track.Ask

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

abbrev Drop (F : Type) := (Kit × Board) × Cache F × Horizon.Report F

def recover (r : Drop F) : Cache F :=
  ((restore (plan r.1.1) r.1.2 r.2.2.1.2,r.2.1.1.2),r.2.1.2)

theorem quick_recover :
    Quick F (fun r : Drop F => tall (plan r.1.1) + extent r.1.2) recover := by
  let e := fun r : Drop F => tall (plan r.1.1) + extent r.1.2
  have t := Quick.fixed (F:=F) e Fixed.var
  have z : Fixed F (fun r : Drop F => (plan r.1.1,r.1.2,r.2.2.1.2)) := by circuit
  have y := (t.thenFixed z).after quick_restore fun _ => le_rfl
  exact (y.pair t.second.first.first.second).pair t.second.first.second

theorem Running.retry (v : Running kit level b D cache)
    (q : Horizon.Useful (plan kit) b c D D' t a₀₀ P 0 rep m) :
    let w := recover ((kit,b),cache,rep)
    Running kit level b D w ∧ potential kit level b D w = escrow kit level cache m := by
  obtain ⟨e,h⟩ := q.refund rfl
  refine ⟨⟨⟨v.tag.live,e,v.tag.recorded⟩,v.store,v.fit,v.black⟩,?_⟩
  rw [← h]
  rfl

theorem Running.retry_time (v : Running kit level b D cache) :
    tall (plan kit) + extent b + 1 ≤ overhead (plan kit) := by
  unfold overhead
  rw [Nat.mul_add,Nat.mul_two]
  have g := v.fit.bound
  omega

end Track
end NR15.Gate
