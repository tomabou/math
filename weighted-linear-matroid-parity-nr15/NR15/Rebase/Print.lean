import NR15.Census.Partition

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

abbrev Shape := ℕ × ℕ × ℕ
def mkDriver (a : Shape) (b : Board) (D : Factors F) : WP.Batch.Driver (Gate.Link F) :=
  driver a.1 a.2.1 a.2.2 b D
def dims (a : Shape) (D : Factors F) : WP.Batch.Dims := (a.1,a.2.1,a.2.2,width D)
def create (a : Shape) (b : Board) (D : Factors F) (w : Mem ℕ) (lo hi : ℕ) :=
  blank b (taken (kernel F) (mkDriver a b D) b w lo hi)

theorem ok (h : Firm b D) (g : upper b D w) (a : Shape) (lo hi σ : ℕ) :
    Good σ (create a b D w lo hi) ∧
      Honest b D lo hi (cell (create a b D w lo hi)) := by
  refine ⟨⟨fun _ => le_rfl,Nat.zero_le _⟩,flush h g ?_⟩
  intro j _ i _ _ _;exact load_eq ..

theorem read (w₁ : Within M q b w lo hi)
    (p : FlatPrice (dims z₀ D) δ k M q τ)
    (e : (extent b:ℝ)+1 ≤ τ) :
    perform (kernel F) k δ (material b w lo hi,mkDriver z₀ b D) (create z₀ b D w lo hi) τ :=
  perform_ok _ w₁ p e

def repeated (_u : Spec) (a : Page F) : Mem (Page F) := fun _ => a

theorem at_start (u : Spec) (a : Page F) (d : Split) (h : len a = 0) (ψ : ℝ) :
    deposit ψ d (repeated u a) = 0 :=
  by simp [deposit,repeated,h]

theorem global (h : Firm b D) (g : upper b D w) (a : Shape)
    (f : Division b d) (σ : ℕ) (u : Spec) :
    SeenAll σ b D d (repeated u (create a b D w (sources b) (extent b))) := by
  have p := ok h g a (sources b) (extent b) σ
  intro j l
  refine ⟨p.1,?_⟩
  intro i v k e y r
  exact p.2 _ ⟨v.1,(f.low l.le).trans v.2.1,v.2.2.trans_le (f.high l)⟩ _ e
    ((f.low l.le).trans y) r

end Rebase
end NR15.Gate
