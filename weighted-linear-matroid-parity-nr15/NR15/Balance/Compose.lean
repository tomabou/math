import NR15.Balance.New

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


namespace New
abbrev Task (F : Type) := (Spec × Board) × Factors F × ℕ
def prep (t : Task F) := input t.1.1 t.1.2 t.2.1 t.2.2
theorem quick_prep : Quick F (fun t : Task F => extent t.1.2) prep := by
  let n := fun t : Task F => extent t.1.2
  have z := Quick.fixed (F:=F) n Fixed.var
  have p₀ := z.first.after quick_sheet fun _ => le_rfl
  have v₁ := (z.first.second.pair z.second.second).after quick_request (fun _ => le_rfl)
  exact ((z.thenFixed (g:=fun v => machine v.1.1 v.1.2 v.2.1) (by circuit)).pair p₀).pair v₁

def tips (b : Board) (n : ℕ) (w : Mem ℕ) (v : Mem (WP.Vector F)) :=
  tab 0 (extent b) fun i => if i < n then w i else WP.hi (v (chief b i))

theorem quick_tips :
    Quick F (fun z : (Board × ℕ) × Mem ℕ × Mem (WP.Vector F) => extent z.1.1)
      (fun z => tips z.1.1 z.1.2 z.2.1 z.2.2) := by
  let H := (Board × ℕ) × Mem ℕ × Mem (WP.Vector F)
  let n := fun z : H => extent z.1.1
  have g := Quick.fixed (F:=F) n Fixed.var
  have q := g.first.first.after quick_marks fun _ => le_rfl
  exact (g.pair q).after (tab_quick (n:=fun x : H × Mem ℕ => extent x.1.1.1)
    (z:=fun _ => 0) (f:=fun x => if x.2 < x.1.1.1.2 then x.1.1.2.1 x.2
      else WP.hi (x.1.1.2.2 (seed x.1.2 x.2))) (by unfold H;circuit) (by circuit)
    (by unfold H;circuit)) fun _ => le_rfl

def read (δ : ℝ) (k : ℕ) : Row (Task F × Mem ℕ) (Mem ℕ) :=
  fun x y T => (extent x.1.1.2:ℝ)+1 ≤ T ∧ ∃ v c,
    Gather.running (kernel F) k δ (prep x.1) v c ∧ c ≤ T ∧
      tips x.1.1.2 x.1.2.2 x.2 v = y

theorem bill_read (s₁ : 0 < δ) (k : ℕ) : Bill F (read (F:=F) δ k) := by
  apply Bill.uniform
  intro I a y T z
  choose v c e f g using fun i => (z i).2
  have t₀ := Paid.input (a:=a) (F:=F) (T:=T)
  have u₁ := t₀.fst.seq (Paid.mono (Paid.pull quick_prep (fun i => (a i).1)) fun i => (z i).1)
  have r₁ := u₁.seq (((Gather.paid (kernel F) k s₁).paid e).mono f)
  have m := (t₀.fst.fst.snd.pair t₀.fst.snd.snd).pair (t₀.snd.pair r₁)
  exact (m.seq (Paid.mono (Paid.pull quick_tips
    (fun i => (((a i).1.1.2,(a i).1.2.2),(a i).2,v i))) fun i => (z i).1)).congr g

def outputs (u : Spec) (b : Board) (D : Factors F) (n : ℕ) (w : Mem ℕ) :=
  tips b n w (vectors u b D n)
def cost (u : Spec) (b : Board) (n : ℕ) (τ : ℝ) := Gather.weight u (places b n) τ

theorem verified (r : Rates u D δ k τ) (a₁ : Fit (tall u) (short u) b) (w : Mem ℕ) (n : ℕ) :
    read δ k (((u,b),D,n),w) (outputs u b D n w) (cost u b n τ) := by
  have p₀ := Gather.weight_floor r (places b n)
  have q : extent b + 1 ≤ 2*tall u := by
    have h₁ := a₁.bound
    have h₂ := r.frame.wide
    omega
  refine ⟨le_trans (by exact_mod_cast q) p₀,vectors u b D n,Gather.credit u (Gather.rates (request b n)) τ,⟨?_,rfl⟩,?_,rfl⟩
  · exact Gather.price_le r (Gather.rates (request b n)) (padded _ _ _) a₁.bound
  exact Gather.weight_le rates_le _ (zero_le_one.trans r.frame.one)

end New


end NR15.Gate
