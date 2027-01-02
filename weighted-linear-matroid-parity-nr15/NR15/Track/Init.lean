import NR15.Track.Success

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

abbrev Seed (F : Type) := (Kit × Board) × Factors F
def seed (l : Kit) (b : Board) (D : Factors F) : Seed F := ((l,b),D)
def call (x : Seed F) : New.Task F × Mem ℕ :=
  (((plan x.1.1,x.1.2),x.2,sources x.1.2),Sponsor.blank)
def born (u : Spec) (b : Board) (z : New.Refill F) : Answer F :=
  let c := keep b z.2.1
  (z.2.1,(marks c,z.2.2),shelf 0 (Census.balanced u c) (repeated u (blank b z.1)))
def span (x : Seed F) := Census.time (plan x.1.1) x.1.2
def init (k : ℕ) (δ : ℝ) : Row (Seed F) (Answer F) :=
  fun x y T => (span x:ℝ)+1 ≤ T ∧ ∃ z t,
    New.supply δ k (call x) z t ∧ t ≤ T ∧ born (plan x.1.1) x.1.2 z = y

theorem quick_born : Quick F (fun z : Seed F × New.Refill F => span z.1)
    (fun z => born (plan z.1.1.1) z.1.1.2 z.2) := by
  let n := fun z : Seed F × New.Refill F => span z.1
  have g : ∀ z : Seed F × New.Refill F, extent z.1.1.2 ≤ n z := by
    intro z;unfold n span Census.time;rw [add_mul,one_mul];omega
  have v := Quick.fixed (F:=F) n Fixed.var
  have u := v.first.first.first.thenFixed (g:=plan) (by circuit)
  have c := (v.first.first.second.pair v.second.second.first).thenFixed
    (g:=fun z => keep z.1 z.2) (by circuit)
  have b₁ := (u.pair c).after Census.quick_balanced (fun _ => le_rfl)
  have b₂ := c.after quick_marks g
  have r₁ := (v.first.first.second.pair v.second.first).after quick_blank g
  exact v.second.second.first.pair ((b₂.pair v.second.second.second).pair
    ((b₁.pair r₁).thenFixed
      (show Fixed F (fun x : Split × Page F => shelf 0 x.1 (fun _ => x.2)) by circuit)))

theorem bill_init (k : ℕ) (pos : 0 < δ) : Bill F (init (F:=F) k δ) := by
  apply Bill.uniform
  intro I x y T r
  choose z t p q v using fun i => (r i).2
  have b : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (r i).1
  have g := ((show Fixed F (@call F) by circuit).paid x b).seq
    (((New.bill_supply pos k).paid p).mono q)
  exact ((Paid.input.pair g).seq ((Paid.pull quick_born (fun i => (x i,z i))).mono
    (fun i => (r i).1))).congr v

end Track
end NR15.Gate
