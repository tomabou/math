import NR15.Gather.Load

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
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {α₀ : Type} {kr : Batch.Kernel F α₀} {dr : Batch.Driver α₀}
    {J : ListId} {sl : Span} {W₀ : ℝ}
namespace Gather

abbrev Request := ℕ × Mem Bool × Mem Bool
abbrev Layout (α : Type) := (Batch.Driver α × Rows) × Request
def seeks (a : Request) (β : Bool) (i : ℕ) :=
  a.2.1 i && decide (a.2.2 i = β)
def indices (a : Request) (β : Bool) := (range a.1).filter fun i => seeks a β i
def take (a : Request) (β : Bool) := extract (seeks a β) a.1
def ask (a : Layout α₀) (β : Bool) : Batch.Work α₀ :=
  ((a.1.1,side a.1.2 β),take a.2 β)

def join (a : Request × Mem (Vector F) × Mem (Vector F)) :=
  tab (empty F) a.1.1 fun i => if a.1.2.2 i then a.2.1 i else a.2.2 i

def readout (kr : Batch.Kernel F α₀) (a : Layout α₀) :=
  tab (empty F) a.2.1 fun i => if a.2.2.1 i then
    kr.run a.1.1 (side a.1.2 (a.2.2.2 i)) i else empty F

theorem listed (a : Request) (β : Bool) : Entries (indices a β) (take a β) :=
  extracted ..

theorem mem_indices {a : Request} :
    i ∈ indices a β ↔ i < a.1 ∧ a.2.1 i = true ∧ a.2.2 i = β := by
  simp [indices,seeks]

theorem join_eq (kr : Batch.Kernel F α₀) (a : Layout α₀) :
    join (a.2,pull kr (ask a true),pull kr (ask a false)) = readout kr a := by
  have z (i : ℕ) (l : i < a.2.1) :
      pull kr (ask a (a.2.2.2 i)) i =
      if a.2.2.1 i then kr.run a.1.1 (side a.1.2 (a.2.2.2 i)) i else empty F := by
    split
    next e => exact hit (listed a.2 _) (mem_indices.mpr ⟨l,e,rfl⟩)
    next e => exact miss (listed a.2 _) fun h => e (mem_indices.mp h).2.1
  funext i
  by_cases l : i < a.2.1
  · simp only [join,readout,tab_in _ _ l,← z i l]
    cases a.2.2.2 i <;> rfl
  exact (tab_out _ _ (le_of_not_gt l)).trans (tab_out _ _ (le_of_not_gt l)).symm

theorem quick_ask (β : Bool) : Quick F (fun a : Layout α₀ => a.2.1) (fun a => ask a β) := by
  have v := quick_extract (F:=F) (n:=fun a : Layout α₀ => a.2.1)
    (g:=fun x => seeks x.1.2 β x.2) (by circuit) (by cases β <;> circuit)
  exact (Quick.fixed _ (show Fixed F (fun a : Layout α₀ =>
    (a.1.1,side a.1.2 β)) by cases β <;> circuit)).pair v

theorem quick_join :
    Quick F (fun a : Request × Mem (Vector F) × Mem (Vector F) => a.1.1) join :=
  tab_quick (n:=fun a : Request × Mem (Vector F) × Mem (Vector F) => a.1.1)
    (z:=fun _ => empty F) (f:=fun a => if a.1.1.2.2 a.2 then a.1.2.1 a.2 else a.1.2.2 a.2)
    (by circuit) (by circuit) (by circuit)

end Gather
end NR15.Gate
