import NR15.Horizon.Apply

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
namespace Panel


/-- A column may have entered after some pending pivot rows. -/
abbrev Page (F : Type) := (ℕ × Mem ℕ) × Grid F × Grid F × Grid F
def len (a : Page F) := a.1.1
def skip (a : Page F) (j : ℕ) := a.1.2 j
def entry (a : Page F) (j i : ℕ) := a.2.1 j i
def first (a : Page F) (k i : ℕ) := a.2.2.1 k i
def second (a : Page F) (k j : ℕ) := a.2.2.2 k j
def tail (a : Page F) (k j : ℕ) := if skip a j ≤ k then second a k j else 0
def operand (a : Page F) (j i k : ℕ) := first a k i * tail a k j
def cell (a : Page F) (j i : ℕ) := entry a j i - ∑ k ∈ range (len a), operand a j i k

def blockKernel (F : Type) [Field F] [DecidableEq F] : WP.Batch.Kernel F (Page F) where
  lhs := fun z => first z.1 z.2.2 z.2.1
  rhs := fun z => tail z.1 z.2.1 z.2.2
  after := fun z => entry z.1 z.2.2.1 z.2.1 - z.2.2.2
  pa := by circuit
  pb := by circuit
  pc := by circuit

theorem raw (a : Page F) (m n r i j : ℕ) :
    (blockKernel F).raw ((r,n,m,len a),a) j i = cell a j i := by
  change entry a j i - (∑ k : Fin (len a), operand a j i k.val) = _
  rw [cell,Finset.sum_range]

theorem quick_cell :
    Quick F (fun z : Page F × ℕ × ℕ => len z.1)
      (fun z => cell z.1 z.2.1 z.2.2) := by
  let X := Page F × ℕ × ℕ
  let S := fun z : X => operand z.1 z.2.1 z.2.2
  let n := fun z : X => len z.1
  have y : Quick F n (fun z => ∑ k ∈ range (n z), S z k) := by
    refine Quick.loop (s:=fun z k => ∑ h ∈ range k, S z h) (d:=fun _ => 0)
      (r:=fun x => x.2 + S x.1.1 x.1.2) (by unfold n X;circuit)
      (Quick.fixed _ ?_) (Quick.fixed _ ?_) ?_ (by simp)
    · simp only [sum_range_zero];circuit
    · unfold S X;circuit
    intro z k _;rw [sum_range_succ]
  have f := Quick.fixed (F:=F) n Fixed.var
  exact (f.pair y).thenFixed (g:=fun z => entry z.1.1 z.1.2.1 z.1.2.2 - z.2)
    (by unfold X;circuit)

def member (b : Board) (lo hi : ℕ) (j : ℕ) := j ∈ cols b ∧ lo ≤ j ∧ j < hi
def Exact (b : Board) (D : Factors F) (lo hi : ℕ) (A : Columns F) :=
  ∀ j, member b lo hi j → ∀ i ∈ rows b, lo ≤ i → i < j → A j i = axis b D j i
def Honest (b : Board) (D : Factors F) (lo hi : ℕ) (A : Columns F) :=
  ∀ j, member b lo hi j → ∀ i, Reached b D i → lo ≤ i → i < j → A j i = axis b D j i

theorem Honest.trim (g : Honest b D lo hi A) (z : Settled b D mask) :
    Exact (keep b mask) D lo hi A := by
  intro j h i v u₁ l
  exact (g _ ⟨z.tr h.1,h.2⟩ i (z.row_iff.mp v) u₁ l).trans (z.eq h.1 v).symm

theorem Honest.shown (g : Honest b D lo hi A) : Shown b D lo hi A := by
  intro j h;obtain ⟨m,v⟩ := mem_pane.mp h
  exact g _ ⟨sites_col m,v⟩

end Panel
end NR15.Gate
