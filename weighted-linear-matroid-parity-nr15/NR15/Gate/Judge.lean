import NR15.Gate.Payout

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

structure Eligible (u : Spec) (b : Board) (D : Factors F) (t : Tape)
    (d : Split) (a : Tags) (δ : ℝ) (k : ℕ) (τ : ℝ)
    (sens : Sensor F X) (x₀ : X) : Prop where
  design : Design u b D t d a
  length : tests t ≤ tall u
  layers : d.1 ≤ 10*scale u
  tails : ∀ j, bar d j ≤ extent b
  rates : Rates u D δ k τ
  cap : (sens.width x₀:ℝ) ≤ τ
  diag : Diagonal b D d (sens.value x₀)

def Ruled (p : Design u b D t d a) (T : Caps) (P : Finset ℕ) (i : ℕ)
    (r : Response) :=
  Chosen b D t P i r.1 ∧
  ∃ v o rt H, Done p v o rt H T (Decision t b i) ∧ r.2 = readerKeys p.model rt

theorem Eligible.run (h : Eligible u b D t d a δ k τ sens x₀)
    (slack : 0 < δ) (g : VectorTable b D t v) :
    ∃ T P i r, Ruled h.design T P i r ∧
    calls sens k slack (engine u b D t d a x₀,v) r (fee u D T τ) := by
  have paid := h.design.circuit h.rates slack h.cap h.diag h.layers (serial u d b t v)
  let xs := order b t (pick b t v)
  have stat := h.design.stat h.rates xs.length ((order_size ..).trans h.length) h.layers
  obtain ⟨o,r,H,T,opt,e,f⟩ := h.rates.frame.scans (cost:=amount b d)
    (xs:=xs) (u:=rack u b D t d a x₀ (serial u d b t v)) stat h.rates.heap paid
    (h.design.table g) (g.trials h.design.okay) rfl (h.design.send v) (transit b) (full F) (b,D)
  have c : Done h.design v o r H T opt := e
  obtain ⟨rfl,P,y⟩ := c.chosen g
  let x := exposed h.design r
  have z := h.rates.estimate T
  refine ⟨T,P,x.1,reply b t x,⟨y,v,o,r,H,c,rfl⟩,z.1,?_,?_,x,f,rfl⟩
  · have s := enqueue_rate h.design h.rates.frame.wide h.layers h.tails x₀
    exact (Nat.cast_le.mpr s).trans (by push_cast;exact z.2)
  have q := h.rates.frame.scale
  have s := Nat.le_mul_of_pos_right (tall u) q
  have y : tests t ≤ 45*tall u*scale u := by
    rw [Nat.mul_assoc]
    have v := h.length;omega
  exact (Nat.cast_le.mpr y).trans (by push_cast;exact z.2)


end NR15.Gate
