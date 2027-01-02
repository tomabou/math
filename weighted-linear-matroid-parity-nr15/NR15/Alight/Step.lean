import NR15.Alight.Complete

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

def refresh (v : Raw F X) (hi : ℕ) (U : Mem ℕ) :=
  tab 0 (extent (board v)) fun i =>
    if decide (cut v ≤ i) && decide (i < hi) then
      if 1 < U i then pos v i (U i-2) + 1 else 0
    else v.2.2 i

theorem quick_refresh :
    Quick F (fun z : (Raw F X × ℕ) × Mem ℕ => extent (board z.1.1))
      (fun z => refresh z.1.1 z.1.2 z.2) :=
  tab_quick (n:=fun z : (Raw F X × ℕ) × Mem ℕ => extent (board z.1.1))
    (z:=fun _ => 0) (f:=fun z =>
      if decide (cut z.1.1.1 ≤ z.2) && decide (z.2 < z.1.1.2) then
        if 1 < z.1.2 z.2 then pos z.1.1.1 z.2 (z.1.2 z.2-2)+1 else 0
      else z.1.1.1.2.2 z.2) (by circuit) (by circuit) (by circuit)

theorem refreshed (y : Passed b D lo K) (f₁ : Firm b D) (g₀ : upper b D w)
    (g : ∀ i ∈ scope b lo hi, L₀ i = value b D w i+1) :
    Passed b D hi (refresh (raw f₀ b D x₀ w lo K) hi L₀) := by
  intro i v l
  let z := raw f₀ b D x₀ w lo K
  rw [refresh,tab_in _ _ (show i < extent (board z) from in_sites v)]
  by_cases q : lo ≤ i
  · rw [ite_eq_left (by change (decide (lo ≤ i) && decide (i < hi)) = true;simp [q,l]),
      pos_eq (in_sites v),g i (mem_pane.mpr ⟨v,q,l⟩)]
    exact decode_value f₁ g₀ (sites_col v)
  rw [ite_eq_right (by change ¬(decide (lo ≤ i) && decide (i < hi)) = true;simp [q])]
  exact y i v (lt_of_not_ge q)

def process (sens : Sensor F X) (δ : ℝ) (k : ℕ) : Row (Raw F X × ℕ) (Mem ℕ) :=
  fun a K T => (extent (board a.1):ℝ)+1 ≤ T ∧ ∃ U c,
    Sponsor.invoice (probe sens) (test F X) (charge F X δ k)
      (scene a.1 a.2) U c ∧ c ≤ T ∧ refresh a.1 a.2 U = K

theorem bill_process (sens : Sensor F X) (a₁ : 0 < δ) (k : ℕ) :
    Bill F (process sens δ k) := by
  apply Bill.uniform
  intro I a m T y
  choose U c g l h₁ using fun i => (y i).2
  have p₀ := Paid.mono (Paid.pull (quick_scene (F:=F)) a) (fun i => (y i).1)
  have z := Paid.input.pair (p₀.seq (((bill_invoice sens a₁ k).paid g).mono l))
  exact (z.seq (Paid.mono (Paid.pull quick_refresh (fun i => (a i,U i))) fun i => (y i).1)).congr h₁

def cost (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (lo hi : ℕ) (τ : ℝ) :=
  ((2*heap f+5:ℕ):ℝ)*estimate f b D w lo hi τ + 1

theorem Works.enumerate (z : Works f₀ b D w δ k τ sens x₀) (s : Segment b lo hi)
    (r : Shown b D lo hi (sens.value x₀)) (y : Passed b D lo K) :
    ∃ L, process sens δ k (raw f₀ b D x₀ w lo K,hi) L (cost f₀ b D w lo hi τ) ∧ Passed b D hi L := by
  obtain ⟨u,q,g⟩ := z.obtained s r y
  refine ⟨_,⟨?_,u,_,q,le_rfl,rfl⟩,refreshed y z.close.firm z.close.high g⟩
  have l := (z.ready s r y).cheap
  have y₀ : (baseN f₀:ℝ)+1 ≤ estimate f₀ b D w lo hi τ := Sponsor.amount_pos.trans l
  have r₀ : (1:ℝ) ≤ ((2*heap f₀+5:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*heap f₀+5)
  have t₁ : (extent b:ℝ) ≤ baseN f₀ := Nat.cast_le.mpr z.close.fit.bound
  unfold cost
  exact (show (extent b:ℝ)+1 ≤ estimate f₀ b D w lo hi τ from (add_le_add_left t₁ _).trans y₀).trans
    ((le_mul_of_one_le_left (by linarith) r₀).trans (le_add_of_nonneg_right zero_le_one))

end Alight
end NR15.Gate
