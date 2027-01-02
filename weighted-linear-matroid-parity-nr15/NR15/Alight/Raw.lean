import NR15.Alight.Result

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
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}
namespace Alight
variable {f₀ : Fees} {v' : Raw F X} {rate : ℕ} {g L₀ : Mem ℕ}
  {α₀ : Buckets.Table F} {η : ℝ}
variable {req : Req F X} {out : Output F X} {t₀ : ℕ}
variable {y₀ : Works f₀ b D w δ k τ sens x₀}

abbrev Input (F X : Type) := (Fees × Board) × (Factors F × X) × Mem ℕ × Split
def packed (x : Input F X) := program x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
def sent (x : Program F X) (K : Mem ℕ) :=
  finish x.1.1.2.1 x.1.1.2.2.1.1 K

def compute (sens : Sensor F X) (δ : ℝ) (k : ℕ) : Row (Input F X) Result :=
  fun a y T => (extent a.1.2:ℝ)+1 ≤ T ∧ ∃ K c,
    run sens δ k (packed a) K c ∧ c ≤ T ∧ sent (packed a) K = y

theorem quick_packed :
    Quick F (fun a : Input F X => extent a.1.2) packed := by
  have z := Quick.fixed (F:=F) (fun a : Input F X => extent a.1.2) Fixed.var
  have u := (z.first.second.pair z.second.second.first).after quick_map fun _ => le_rfl
  exact ((z.first.first.pair u).pair z.second.first).pair z.second.second.second

theorem paid (sens : Sensor F X) (l₀ : 0 < δ) (k : ℕ) :
    Bill F (compute sens δ k) := by
  apply Bill.uniform
  intro I a y T g
  choose K c o l e using fun i => (g i).2
  have v := Paid.mono (Paid.pull (quick_packed (F:=F)) a) (fun i => (g i).1)
  have v₁ := v.seq (((bill_run sens l₀ k).paid o).mono l)
  have f := (v.fst.fst.snd.fst.pair (v.fst.fst.snd.snd.fst.fst.pair v₁))
  exact (f.seq (Paid.mono (Paid.pull quick_finish
    (fun i => ((a i).1.2,marks (a i).1.2,K i))) fun i => (g i).1)).congr e

def costAll (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (d : Split) (τ : ℝ) :=
  baseN f + bill f b D w d τ

theorem Works.verify (z : Works f₀ b D w δ k τ sens x₀) (v₁ : Division b d)
    (a₁ : Strip b D d (sens.value x₀)) :
    ∃ y, Complete b D y ∧ compute sens δ k ((f₀,b),(D,x₀),w,d) y (costAll f₀ b D w d τ) := by
  obtain ⟨K,q,g⟩ := z.all v₁ a₁
  exact ⟨_,g,add_le_add (Nat.cast_le.mpr z.close.fit.bound) q.1,K,_,q,
    le_add_of_nonneg_left (by positivity),rfl⟩

theorem Complete.row {z : Result} (x₁ : Complete b D z) (a₁ : j ∈ cols (keep b z.1)) :
    EndAt (rows (keep b z.1)) (axis (keep b z.1) D j) (z.2 j) := by
  rw [x₁.tip _ (x₁.live.tr a₁)]
  constructor
  · intro a
    obtain ⟨v,u⟩ := tip_lit a
    have y := x₁.live.row_iff.mpr v
    exact ⟨y,by rw [x₁.live.eq a₁ y];exact u⟩
  intro i v l
  rw [x₁.live.eq a₁ v]
  exact by_contra fun m => l.not_gt (lit_tip ⟨x₁.live.row_iff.mp v,m⟩)

end Alight
end NR15.Gate
