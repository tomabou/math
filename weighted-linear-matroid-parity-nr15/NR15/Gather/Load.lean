import NR15.Gate.Judge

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

def scatter (d : Mem ℕ) (v : Mem (Vector F)) : ℕ → Mem (Vector F)
  | 0 => fun _ => empty F
  | k+1 => store (scatter d v k) (d k) (v k)
abbrev Feed (F : Type) := ListId × Mem (Vector F)
def returned (a : Feed F) := scatter a.1.2 a.2 a.1.1
theorem quick_scatter : Quick F (fun a : Feed F => a.1.1) returned := by
  refine Quick.loop (F:=F) (b:=fun a : Feed F => a.1.1) (s:=fun a : Feed F => scatter a.1.2 a.2) (d:=fun _ => 0)
    (n:=fun a => a.1.1)
    (r:=fun a => store a.2 (a.1.1.1.2 a.1.2) (a.1.1.2 a.1.2))
    (by circuit) (Quick.fixed _ ?_) (Quick.fixed _ (by circuit))
    (fun _ _ _ => rfl) (by simp)
  simp only [scatter];circuit

def pull (kr : Batch.Kernel F α₀) (w : Batch.Work α₀) :=
  returned (w.2,kr.all w)
def Charge (δ : ℝ) (k : ℕ) (d : Batch.Dims) (n m : ℕ) (e : ℝ) :=
  ∃ x y z W, Batch.Tile δ k d x y z W ∧ Batch.bill d n m W ≤ e
def read (kr : Batch.Kernel F α₀) (k : ℕ) (δ : ℝ) :
    Row (Batch.Work α₀) (Mem (Vector F)) :=
  fun w v t => Charge δ k w.1.1.1 w.1.2.1 w.2.1 t ∧ v = pull kr w

theorem reader (kr : Batch.Kernel F α₀) (k : ℕ) (s : 0 < δ) :
    Bill F (read kr k δ) := by
  apply Bill.uniform
  intro I a b T h
  choose x y z W u c using fun i => (h i).1
  have v := Batch.tiles (work:=a) s u c
  have q := kr.pay_all (work:=a) s u c
  have e (i : I) : ((a i).2.1:ℝ) ≤ T i := (v.areas.1 i).2.1
  exact ((Paid.input.snd.pair q).seq (quick_scatter.app
    (a:=fun i => ((a i).2,kr.all (a i))) v.budget e)).congr (fun i => (h i).2.symm)

theorem hit (h : Entries P J) (g : i ∈ P) :
    pull kr ((dr,sl),J) i = kr.run dr sl i := by
  obtain ⟨k,l,rfl⟩ := (h.mem _).mp g
  let w : Batch.Work α₀ := ((dr,sl),J)
  have v (n) (m : k < n) (a : n ≤ J.1) :
      scatter J.2 (kr.all w) n (J.2 k) = kr.run dr sl (J.2 k) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [scatter]
      rcases (Nat.lt_succ_iff.mp m).eq_or_lt with rfl|u
      · rw [store_same];exact kr.get w l
      rw [store_other _ _ (h.order _ _ u a).ne]
      exact ih u (Nat.le_of_succ_le a)
  exact v J.1 l le_rfl

theorem miss (h : Entries P J) (g : i ∉ P) :
    pull kr ((dr,sl),J) i = empty F := by
  let w : Batch.Work α₀ := ((dr,sl),J)
  have v (n) (m : n ≤ J.1) : scatter J.2 (kr.all w) n i = empty F := by
    induction n with
    | zero => rfl
    | succ n ih => rw [scatter,store_other _ _ (show i ≠ J.2 n from fun e => g ((h.mem i).mpr ⟨n,m,e.symm⟩)),
        ih (Nat.le_of_succ_le m)]
  exact v J.1 le_rfl

end Gather
end NR15.Gate
