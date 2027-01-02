import NR15.Panel.Clear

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
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}


abbrev Material := (Board × Mem ℕ) × ℕ × ℕ
def material (b : Board) (w : Mem ℕ) (lo hi : ℕ) : Material := ((b,w),lo,hi)
def ask (z : Material × WP.Batch.Driver X) :=
  task z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2
def refresh (kr : WP.Batch.Kernel F X) (z : Material × WP.Batch.Driver X) :=
  blank z.1.1.1 (Gather.readout (strict kr) (ask z))

theorem quick_request : Quick F (fun z : Material => extent z.1.1)
    (fun z => request z.1.1 z.1.2 z.2.1 z.2.2) := by
  let n := fun z : Material => extent z.1.1
  have v := Quick.fixed (F:=F) n Fixed.var
  have h := v.first.first.after quick_chosen fun _ => le_rfl
  have d₁ := (v.pair h).after
    (tab_quick (F:=F) (n:=fun z : Material × Mem Bool => extent z.1.1.1)
      (z:=fun _ => false) (f:=fun z => needed z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2)
      (by circuit) (by circuit) (by circuit)) (fun _ => le_rfl)
  exact (v.thenFixed (g:=n) (by unfold n;circuit)).pair
    (d₁.pair (tab_quick (n:=n) (z:=fun _ => false) (f:=fun z => ink z.1.1.1 z.2)
      (by unfold n;circuit) (by circuit) (by circuit)))

theorem quick_ask :
    Quick F (fun z : Material × WP.Batch.Driver X => extent z.1.1.1) ask := by
  let n := fun z : Material × WP.Batch.Driver X => extent z.1.1.1
  have v := Quick.fixed (F:=F) n Fixed.var
  have p₁ := (v.first.first.first.pair v.first.second).after quick_panel fun _ => le_rfl
  exact (v.second.pair p₁).pair (v.first.after quick_request (fun _ => le_rfl))

def perform (kr : WP.Batch.Kernel F X) (k : ℕ) (δ : ℝ) :
    Row (Material × WP.Batch.Driver X) (Page F) :=
  fun z y T => (extent z.1.1.1:ℝ)+1 ≤ T ∧ Gather.Fits k δ (ask z) T ∧ refresh kr z = y

theorem bill_perform (kr : WP.Batch.Kernel F X) (k : ℕ) (s : 0 < δ) :
    Bill F (perform kr k δ) := by
  apply Bill.uniform
  intro I a y T h
  have v₁ := Paid.mono (Paid.pull (quick_ask (F:=F)) a) (fun i => (h i).1)
  have l := v₁.seq ((Gather.paid (strict kr) k s).paid
    (b:=fun i => Gather.readout (strict kr) (ask (a i))) (T:=T) fun i => ⟨(h i).2.1,rfl⟩)
  have v := Paid.input (F:=F) (a:=a) (T:=T)
  exact ((v.fst.fst.fst.pair l).seq ((Paid.pull quick_blank
    (fun i => ((a i).1.1.1,Gather.readout (strict kr) (ask (a i))))).mono fun i =>
      (h i).1)).congr fun i => (h i).2.2

end Panel
end NR15.Gate
