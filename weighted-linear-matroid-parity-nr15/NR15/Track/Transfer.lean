import NR15.Track.Delta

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

abbrev Answer (F : Type) := Mem Bool × Cache F
def transfer (k : ℕ) (δ : ℝ) : Row (Delta F) (Answer F) :=
  fun x y T => (close x:ℝ)+1 ≤ T ∧ ∃ s r, Rebase.choose k δ (input x) s r ∧
    r ≤ T ∧ (lift (x,s):ℝ)+1 ≤ T ∧
    ∃ z t, compute (sensor F) δ k (task (x,s)) z t ∧ t ≤ T ∧
      (z.1,pass (x,s,z)) = y

theorem bill_transfer (k : ℕ) (p : 0 < δ) : Bill F (transfer (F:=F) k δ) := by
  apply Bill.uniform
  intro I a y T r
  choose s v e g h z t u q l using fun i => (r i).2
  have b : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (r i).1
  have h₁ := (quick_input.app b (a:=a) (fun i => le_trans
    (Nat.cast_le.mpr (show slope (a i) ≤ close (a i) from Nat.le_add_left ..))
    ((le_add_of_nonneg_right zero_le_one).trans (r i).1))).seq
      (((bill_choose k p).paid e).mono g)
  have x := (Paid.input.pair h₁).seq
    ((Paid.pull quick_task (fun i => (a i,s i))).mono h)
  have d₀ := x.seq (((Alight.paid (sensor F) p k).paid u).mono q)
  have o := (Paid.input.pair (h₁.pair d₀)).seq
    ((Paid.pull quick_pass (fun i => (a i,s i,z i))).mono (fun i => (r i).1))
  exact (d₀.fst.pair o).congr l

theorem Facing_bounds (v : Facing (plan kit) (mode kit) level.M level.q b D w s₁)
    (f : Fit (tall (plan kit)) (short (plan kit)) b) (x : Delta F)
    (h : target x = b) (e : x.1.1.1.1 = kit) :
    close x + 1 ≤ overhead (plan kit) ∧ lift (x,s₁) + 1 ≤ 2*overhead (plan kit) := by
  have t₀ := f.bound
  simp only [close,lift,prep,reads,slope,h,e,v.amount,overhead]
  constructor
  · rw [mul_add,mul_two];omega
  have h₀ := Nat.mul_le_mul_right (Census.segments (plan kit)) t₀
  linarith only [h₀,t₀,Nat.zero_le (tall (plan kit)*Census.segments (plan kit)),Nat.zero_le (tall (plan kit))]

theorem kept_black (h : Firm c D') (r : Settled c D' mask) (g : (blackSites c).card ≤ Q) :
    (blackSites (keep c mask)).card ≤ Q := by
  refine le_trans (card_le_card ?_) g
  intro i v
  obtain ⟨e,u₁⟩ := mem_dark.mp v
  rw [h.remaining r] at e
  exact mem_dark.mpr ⟨(mem_filter.mp e).1,u₁⟩

end Track
end NR15.Gate
