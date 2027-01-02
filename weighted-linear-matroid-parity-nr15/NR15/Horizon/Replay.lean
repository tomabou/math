import NR15.Horizon.Pick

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
variable {g : Prepared u b c D D' t a₁ d sens x₀ δ k τ}
  {r₁ : j ≤ tests t + 1} {w₁ : Archive b D a}
  {p₀ : Complete (part b c a₁ j) D' z}
abbrev State (F X : Type) := Mode F X × Bool × Report F
def test (x : State F X) := x.2.1
def advance (x : Job F X) (n : ℕ) (y : Report F × Tags) : State F X :=
  ((x.1,y.2,2*n),failed y.1 (budget x) x.2.2,y.1)
def step (sens : Sensor F X) (k : ℕ) (h : 0 < δ) : Row (State F X) (State F X) :=
  fun z w c => test z = true ∧ 1 ≤ c ∧ (budget z.1 + 1:ℕ) + (1:ℝ) ≤ c ∧
    ∃ r, issue sens k h (assemble z.1) r c ∧ advance (assemble z.1) z.1.2.2 r = w

theorem paid_step (sens : Sensor F X) (k : ℕ) (h : 0 < δ) : Bill F (step sens k h) := by
  apply Bill.uniform
  intro I a y T z
  choose r g e using fun i => (z i).2.2.2
  have b₁ : Budget T := fun i => (z i).2.1
  have t₀ := Paid.input (a:=a) (F:=F) (T:=T)
  have j₁ := t₀.fst.seq (Paid.mono (Paid.pull quick_pick (fun i => (a i).1))
    fun i => (z i).2.2.1)
  have z₁ := j₁.seq ((paid_issue sens k h).paid g)
  exact ((j₁.pair (t₀.fst.snd.snd.pair z₁)).thenFixed
    (show Fixed F (fun z : Job F X × ℕ × Report F × Tags => advance z.1 z.2.1 z.2.2)
      by circuit) b₁).congr e

def dummy (F : Type) [Field F] : Report F :=
  ((((0,0),(0,fun _ => 0),fun _ => false),fun _ => 0),(0,fun _ => false),
    (fun _ => 0),fun _ => ((0,0),fun _ => 0))
def rounds (u : Spec) := 2 * height u + 4
def entry (v : Desk F X × Tags) : State F X × ℕ :=
  (((v.1,v.2,1),true,dummy F),rounds v.1.1.1)
def replay (sens : Sensor F X) (k : ℕ) (h : 0 < δ) : Row (Desk F X × Tags) (Report F) :=
  fun v q c => 1 ≤ c ∧ ∃ z,
    Stopped (step sens k h) test (entry v) z c ∧ z.2.2 = q

theorem paid_replay (sens : Sensor F X) (k : ℕ) (h : 0 < δ) :
    Bill F (replay sens k h) := by
  apply Bill.uniform
  intro I a q c z
  choose y g e using fun i => (z i).2
  have b₁ : Budget c := fun i => (z i).1
  have t₀ := (show Fixed F (@entry F _ X) by circuit).paid a b₁
  have p₂ := (paid_step sens k h).stop (test:=test) (by circuit) (fun z => ⟨z.1,z.2.1⟩)
  exact (t₀.seq (p₂.paid g)).snd.snd.congr e
end Horizon

end NR15.Gate
