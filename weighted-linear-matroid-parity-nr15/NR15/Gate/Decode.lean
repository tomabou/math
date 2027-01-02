import NR15.Gate.Before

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

def flag (x : Output) : Mem Bool := if x.1 = 0 then (fun _ => false) else x.2.2
def verdict (b : Board) (t : Tape) (x : Output) : Verdict :=
  (progress t x.1,extract (flag x) (extent b),flag x)
def exposed (p : Design u b D t d a) (r : Reply F) : Output :=
  report (full F) ((tall u,height u),transit b,(b,D),r)

theorem fixed_flag : Fixed F flag := by circuit
theorem quick_verdict :
    Quick F (fun x : Board × Tape × Output => extent x.1)
      (fun x => verdict x.1 x.2.1 x.2.2) := by
  have h := Quick.fixed (F:=F) (fun x : Board × Tape × Output => extent x.1) Fixed.var
  have z := quick_extract (F:=F) (n:=fun x : Board × Tape × Output => extent x.1)
    (g:=fun x => flag x.1.2.2 x.2) (by circuit)
    ((Fixed.var.fst.snd.snd.seq fixed_flag).get Fixed.var.snd)
  exact (h.thenFixed (g:=fun x => progress x.2.1 x.2.2.1) (by circuit)).pair
    (z.pair (h.second.second.thenFixed fixed_flag))

theorem First.sub (e : First b D t P i) : P ⊆ rows b := by
  rcases e with ⟨_,rfl,_⟩|⟨j,h,v,s,m⟩
  · exact empty_subset _
  exact m.sub

theorem chosen {x : Output} (e : First b D t P x.1) (g : Mask P (flag x)) :
    Chosen b D t P x.1 (verdict b t x) := by
  refine ⟨e,rfl,extract_spec fun i => ?_,g⟩
  exact ⟨fun h => ⟨(row.mp (e.sub h)).1,(g i).mpr h⟩,fun h => (g i).mp h.2⟩

def Decision (t : Tape) (b : Board) (id : ℕ) : Option Test :=
  if id = 0 then none else some (attempt b t (id-1))

theorem Done.chosen (c : Done p v o rt H₀ T opt) (g : VectorTable b D t v) :
    opt = Decision t b (exposed p rt).1 ∧
    ∃ P, Chosen b D t P (exposed p rt).1 (verdict b t (exposed p rt)) := by
  have y : (exposed p rt).1 = opt.elim 0 (fun m => m.1+1) := c.outcome.number
  cases opt with
  | none =>
    change (exposed p rt).1 = 0 at y
    refine ⟨by simp [Decision,y],∅,Gate.chosen (by rw [y];exact c.none g) ?_⟩
    intro i;simp [flag,y]
  | some m =>
    obtain ⟨i,h,rfl,z,P,w,u⟩ := c.some g
    change (exposed p rt).1 = i+1 at y
    refine ⟨by simp [Decision,y],P,Gate.chosen (.inr ⟨i,h,y,z,w⟩) ?_⟩
    rw [flag,ite_eq_right (show (exposed p rt).1 ≠ 0 by omega)]
    exact u


end NR15.Gate
