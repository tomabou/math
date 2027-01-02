import NR15.Rebase.Print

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

abbrev Source (F : Type) := ((Shape × Board) × Factors F × Mem ℕ) × Split
def start (s : Shape) (b : Board) (D : Factors F) (w : Mem ℕ) (d : Split) :
    Source F := (((s,b),D,w),d)
def batch (x : Source F × ℕ) :=
  let v := x.1.1
  (material v.1.2 v.2.2 (bar x.1.2 x.2) (bar x.1.2 (x.2+1)),mkDriver v.1.1 v.1.2 v.2.1)
def spread (k : ℕ) (δ : ℝ) : Row (Source F) (Mem (Page F)) :=
  series (fun x => x.2.1) (fun _ => emptyPage F)
    (fun x => perform (kernel F) k δ (batch x))

theorem bill_spread (k : ℕ) (e : 0 < δ) : Bill F (spread (F:=F) k δ) := by
  apply bill_series (by circuit) (by circuit)
  apply Bill.uniform
  intro I a y T r
  have f : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (r i).1
  exact ((show Fixed F (@batch F) by circuit).paid a f).seq
    ((bill_perform (kernel F) k e).paid r)

theorem scatter (h : Firm b D) (g : upper b D w)
    (e : Sliced M q b w d) (v : (extent b:ℝ)+1 ≤ φ)
    (p : FlatPrice (dims z₀ D) δ k M q φ) (σ : ℕ) (ψ : ℝ) :
    ∃ a, spread k δ (start z₀ b D w d) a (1+d.1*φ) ∧ SeenAll σ b D d a ∧
      deposit ψ d a = 0 := by
  let f := fun j => create z₀ b D w (bar d j) (bar d (j+1))
  have y : 1 ≤ φ := (le_add_of_nonneg_left (by positivity)).trans v
  have q₁ := zero_le_one.trans y
  refine ⟨tab (emptyPage F) d.1 f,⟨le_add_of_nonneg_right (by positivity),fun _ => φ,f,
    fun j l => ⟨y,read (e j l) p v⟩,?_,rfl⟩,?_,?_⟩
  · change (∑ _ ∈ range d.1, φ) ≤ _
    simp
  · intro j l
    rw [tab_in _ _ l]
    exact ok h g _ _ _ _
  exact sum_eq_zero fun _ l => by
    rw [tab_in _ _ (mem_range.mp l),show len (f _) = 0 from rfl,Nat.cast_zero,zero_mul]

end Rebase
end NR15.Gate
