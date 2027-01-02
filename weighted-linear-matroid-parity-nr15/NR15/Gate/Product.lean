import NR15.Gate.Lines

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j p q r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense

abbrev Link (F : Type) := Board × Factors F
def kernel (F : Type) [Field F] [DecidableEq F] : Batch.Kernel F (Link F) where
  lhs := fun x => left x.1.2 (outgoing x.1.1 x.2.1) x.2.2
  rhs := fun x => right x.1.2 x.2.1 (incoming x.1.1 x.2.2)
  after := fun x => if gate x.1.1 x.2.2.1 x.2.1 then
    base x.1.2 (outgoing x.1.1 x.2.1) (incoming x.1.1 x.2.2.1) - x.2.2.2 else 0
  pa := by circuit
  pb := by circuit
  pc := by circuit

def driver (r Q w : ℕ) (b : Board) (D : Factors F) : Batch.Driver (Link F) :=
  ((r,Q,w,width D),b,D)

theorem load_eq (r Q w : ℕ) (b : Board) (D : Factors F) (j i : ℕ) :
    (kernel F).raw (driver r Q w b D) j i = axis b D j i := by
  simp only [Batch.Kernel.raw,kernel,driver,Batch.inner,axis,access,dot]
  rfl 

theorem kernel_data (h : Legal b D) (f : Fit N Q b)
    (j : ℕ) (e : j ∈ cols b) (r w : ℕ) :
    Data ((kernel F).run (driver r Q w b D) (side (sheet N Q b) (ink b j)) j) (axis b D j) := by
  have y : Only (rows b) (hue b) (axis b D j) (ink b j) :=
    ⟨fun _ a => (axis_mem a).1,h.pure j e⟩
  exact WP.fill (y.lists f.cover) (fun _ _ => load_eq ..)

theorem quick_dot {n i j : X → ℕ} {l r : X → Grid F}
    (v : Fixed F n) (x : Fixed F i) (y : Fixed F j) (a : Fixed F l) (b : Fixed F r) :
    Quick F n (fun x => dot (l x) (r x) (n x) (i x) (j x)) := by
  let S := fun x k => dot (l x) (r x) k (i x) (j x)
  refine Quick.loop (s:=S) (d:=fun _ => 0)
    (r:=fun z => z.2 + l z.1.1 (i z.1.1) z.1.2 * r z.1.1 z.1.2 (j z.1.1))
    v (Quick.fixed _ ?_) (Quick.fixed _ ?_) ?_ (by simp)
  · simp only [S,dot,Finset.univ_eq_empty,sum_empty];circuit
  · have g := Fixed.var (F:=F) (X:=(X × ℕ) × F)
    have f := g.fst.fst
    exact g.snd.add ((((f.seq a).get (f.seq x)).get g.fst.snd).mul
      (((f.seq b).get g.fst.snd).get (f.seq y)))
  intro x k _
  dsimp only [S,dot]
  rw [Fin.sum_univ_castSucc]
  rfl

def full (F : Type) [Field F] [DecidableEq F] : Atlas.Sensor F (Link F) where
  value := fun a => axis a.1 a.2
  width := fun a => width a.2
  cell := by
    let X := Link F × ℕ × ℕ
    have z := quick_dot (F:=F) (n:=fun x : X => width x.1.2)
      (i:=fun x => outgoing x.1.1 x.2.2) (j:=fun x => incoming x.1.1 x.2.1)
      (l:=fun x => left x.1.2) (r:=fun x => right x.1.2)
      (by circuit) (by circuit) (by circuit) (by circuit) (by circuit)
    have u := Quick.fixed (F:=F) (fun x : X => width x.1.2) Fixed.var
    exact (u.pair z).thenFixed (g:=fun x : X × F => if gate x.1.1.1 x.1.2.1 x.1.2.2 then
      Root.Port.base x.1.1.2 (outgoing x.1.1.1 x.1.2.2) (incoming x.1.1.1 x.1.2.1) - x.2 else 0) (by circuit)


end NR15.Gate
