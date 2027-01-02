import NR15.Gather.Funds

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

def planOf (m : Engine F X) : Plan F := (m.1.1,m.2.2,m.1.2.1)
def runAt (m : Engine F X) := terms m.1.1.1 m.1.1.2 m.2.2 m.1.2.1
def search (sens : Sensor F X) (k : ℕ) (slack : 0 < δ) : Row (Engine F X) Response :=
  fun m r t => 1 ≤ t ∧ ((extent m.1.1.2+tall m.1.1.1:ℕ):ℝ) ≤ t ∧
    ∃ v c d, c ≤ t ∧ d ≤ t ∧ running (term F) k δ (runAt m) v c ∧
      calls sens k slack (m,v) r d

theorem bill (sens : Sensor F X) (k : ℕ) (slack : 0 < δ) :
    Bill F (search sens k slack) := by
  apply Bill.uniform
  intro I a b T h
  choose v c d e g l r using fun i => (h i).2.2
  have bud : Budget T := fun i => (h i).1
  have w := Fixed.var.paid (F:=F) a bud
  have q := ((show Fixed F (planOf (F:=F) (X:=X)) by circuit).paid a bud).seq
    (quick_terms.app (a:=fun i => planOf (a i)) bud fun i => (h i).2.1)
  have f := ((paid (term F) k slack).paid (a:=fun i => runAt (a i)) (b:=v) (T:=c) l).mono e
  exact (w.pair (q.seq f)).seq (((paid_calls sens k slack).paid
    (a:=fun i => (a i,v i)) (b:=b) (T:=d) r).mono g)

def cost (u : Spec) (D : Factors F) (T : Caps) (t : Tape) (τ : ℝ) :=
  fee u D T τ + weight u (chargeAt t) τ

theorem verified (h : Eligible u b D t d a δ k τ sens x₀) (slack : 0 < δ) :
    ∃ T P i r, Ruled h.design T P i r ∧
    search sens k slack (engine u b D t d a x₀) r (cost u D T t τ) := by
  obtain ⟨T,P,i,r,q,f⟩ := h.run slack (table h.design)
  have e := weight_floor h.rates (chargeAt t)
  have g : fee u D T τ ≤ cost u D T t τ :=
    le_add_of_nonneg_right (le_trans (by positivity) e)
  have y : weight u (chargeAt t) τ ≤ cost u D T t τ :=
    le_add_of_nonneg_left (zero_le_one.trans f.1)
  have v : extent b + tall u ≤ 2*tall u := by have := h.design.shape.bound;omega
  refine ⟨T,P,i,r,q,f.1.trans g,?_,vectors u b D t,_,_,?_,g,⟨funded h.design h.rates,rfl⟩,f⟩
  · apply le_trans _ (e.trans y)
    exact_mod_cast v
  exact (weight_le (volume_le h.design) u (zero_le_one.trans h.rates.frame.one)).trans y

end Gather
end NR15.Gate
