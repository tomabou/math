import NR15.Gate.Probe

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

def wanted (b : Board) (t : Tape) (v : Mem (Vector F)) :=
  (range (tests t)).filter fun i => accepts b t v i
def pick (b : Board) (t : Tape) (v : Mem (Vector F)) :=
  extract (accepts b t v) (tests t)

theorem picked (b : Board) (t : Tape) (v : Mem (Vector F)) :
    Entries (wanted b t v) (pick b t v) := extracted ..

theorem want : i ∈ wanted b t v ↔ i < tests t ∧
    0 < WP.hi (v (attempt b t i).2.1) ∧ 0 < WP.hi (v (attempt b t i).2.2) ∧
    (attempt b t i).2.1 ≠ (attempt b t i).2.2 := by
  simp [wanted,accepts,and_assoc]

theorem VectorTable.admitted (g : VectorTable b D t v) (w : Ready b D t)
    (e : i ∈ wanted b t v) :
    Trial (rows b) (ticketSet b t) (probes b t D) (attempt b t i) := by
  obtain ⟨a,l,r,n⟩ := want.mp e
  obtain ⟨x,y⟩ := w.small i a
  refine ⟨in_slot b x,in_slot b y,?_,?_,n⟩
  · rw [attempt,at_slot];exact (g.sees x).mp l
  · rw [attempt,at_slot];exact (g.sees y).mp r

theorem VectorTable.invite (g : VectorTable b D t v) (w : Ready b D t)
    (a : i < tests t) (s : P ⊆ rows b) (e : task b D t i P) : i ∈ wanted b t v := by
  obtain ⟨x,y⟩ := w.small i a
  refine want.mpr ⟨a,(g.sees x).mpr ?_,(g.sees y).mpr ?_,?_⟩
  · exact by_contra fun h => e.nonzero fun k l => not_present.mp h _ (s l)
  · exact by_contra fun h => e.swap.nonzero fun k l => not_present.mp h _ (s l)
  intro m
  have r := Nat.add_left_cancel (show extent b + (trial t i).2.1 = extent b + (trial t i).2.2 from m)
  have z : leftOf b D t i = rightOf b D t i := by rw [leftOf,rightOf,r]
  unfold task at e
  rw [z] at e
  exact (Miss.refl _ _ _ _).fail s e

theorem missed (l : lost (rows b) (cols b) (axis b D) (probes b t D) (attempt b t i)) :
    denied b D t i := by
  simp only [lost,attempt,at_slot] at l
  exact fun _ w => l.fail w

def order (b : Board) (t : Tape) (z : ListId) : Schedule :=
  (List.range z.1).map fun i => attempt b t (z.2 i)

theorem order_length (b : Board) (t : Tape) (z : ListId) :
    (order b t z).length = z.1 := by simp [order]
theorem in_order {m : Test} :
    m ∈ order b t z ↔ ∃ j < z.1, attempt b t (z.2 j) = m := by simp [order]
theorem order_at (l : i < (order b t z).length) :
    (order b t z)[i] = attempt b t (z.2 i) := by simp [order]

theorem VectorTable.trials (g : VectorTable b D t v) (w : Ready b D t) :
    Trials (rows b) (ticketSet b t) (probes b t D) (order b t (pick b t v)) := by
  intro m e
  obtain ⟨j,u,rfl⟩ := in_order.mp e
  exact g.admitted w ((picked ..).atIndex u)

theorem order_size (b : Board) (t : Tape) (v : Mem (Vector F)) :
    (order b t (pick b t v)).length ≤ tests t := by
  rw [order_length]
  exact (picked ..).count fun _ e => (want.mp e).1


end NR15.Gate
