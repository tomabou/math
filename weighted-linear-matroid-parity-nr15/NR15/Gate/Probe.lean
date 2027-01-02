import NR15.Gate.Enqueue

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

def slot (b : Board) (k : ℕ) := extent b + k
def ticketSet (b : Board) (t : Tape) := (range (size t)).image (slot b)
def probes (b : Board) (t : Tape) (D : Factors F) : Columns F :=
  fun i => endpoint b D t (i-extent b)
def attempt (b : Board) (t : Tape) (i : ℕ) : Test :=
  (i,slot b (trial t i).2.1,slot b (trial t i).2.2)

theorem at_slot (b : Board) (t : Tape) (D : Factors F) (k : ℕ) :
    probes b t D (slot b k) = endpoint b D t k := by simp [slot,probes]
theorem ticket : i ∈ ticketSet b t ↔ ∃ j < size t, slot b j = i := by
  simp [ticketSet]
theorem in_slot (b : Board) (h : i < size t) : slot b i ∈ ticketSet b t :=
  ticket.mpr ⟨i,h,rfl⟩

def VectorTable (b : Board) (D : Factors F) (t : Tape) (v : Mem (Vector F)) :=
  ∀ j < size t, Data (v (slot b j)) (endpoint b D t j)

namespace Design

variable (h : Design u b D t d a)
include h
theorem bounded (g : i ∈ ticketSet b t) : extent b ≤ i ∧ i < tall u := by
  obtain ⟨j,v,rfl⟩ := ticket.mp g
  exact ⟨Nat.le_add_right ..,(Nat.add_lt_add_left v _).trans_le h.small⟩
theorem termInk (g : i < size t) : h.model.ink (slot b i) = color t i := by
  change colorAt u b t _ = _
  have v := h.bounded (in_slot b g)
  rw [colorAt,inks,tab_in _ _ v.2,ite_eq_right v.1.not_gt,slot,Nat.add_sub_cancel_left]

theorem table {v : Mem (Vector F)} (r : VectorTable b D t v) :
    Table (h.level d.1) (ticketSet b t) (probes b t D) v := by
  have s (i : ℕ) : Short (rows b) (probes b t D i) (h.level d.1).cut :=
    fun j g k => False.elim (((row.mp g).1.trans_eq h.groups.top.symm).not_ge k)
  refine ⟨fun _ g => h.groups.top.le.trans (h.bounded g).1, fun _ g => (h.bounded g).2,
    ?_,?_,fun _ _ => s _⟩
  · intro i g
    obtain ⟨j,e,rfl⟩ := ticket.mp g
    refine Back.show_data ?_ (fun _ a => (term_mem a)) (s _)
    rw [at_slot];exact r _ e
  intro i g
  obtain ⟨j,e,rfl⟩ := ticket.mp g
  rw [at_slot,h.termInk e]
  exact ⟨fun _ z => term_mem z,h.okay.pure _ e⟩

end Design

def accepts (b : Board) (t : Tape) (v : Mem (Vector F)) (i : ℕ) :=
  decide (0 < WP.hi (v (attempt b t i).2.1)) && decide (0 < WP.hi (v (attempt b t i).2.2)) &&
    decide ((attempt b t i).2.1 ≠ (attempt b t i).2.2)

theorem VectorTable.sees {v : Mem (Vector F)} (r : VectorTable b D t v) (h : i < size t) :
    0 < WP.hi (v (slot b i)) ↔ Present (rows b) (endpoint b D t i) := by
  have x := r i h
  constructor
  · intro w
    rcases x.high with e|e
    · exact False.elim (w.ne e.1.symm)
    exact ⟨_,term_mem e.2,e.2⟩
  rintro ⟨j,_,e⟩
  exact (Nat.succ_pos j).trans_le (x.large _ e)


end NR15.Gate
