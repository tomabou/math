import NR15.Horizon.Enlarge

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
def view (x : X) (n : ℕ) (c : Board) (v : Mem (WP.Vector F)) : Extra F X :=
  ((x,n),marks c,v)

structure Link (b c : Board) (D : Factors F) (n : ℕ) (v : Mem (WP.Vector F)) : Prop where
  get : ∀ i ∈ cols c, n ≤ i → ∀ k ∈ rows c,
    WP.vec (v (chief b i)) k = axis c D i k

theorem link (z : RawAdds b D c D') (g : New.Accurate u c D') (w₁ : Settled c D' mask) :
    Link c (keep c mask) D' (extent b) (New.vectors u c D' (extent b)) := by
  constructor
  intro j a₀ r i h
  have a₂ := w₁.tr a₀
  have v₁ := (origin c).mem _ a₂
  have l : extent b ≤ chief c j := by
    by_contra! r₀
    have t₀ : chief c j ∈ cols b := col.mpr
      ⟨z.low _ (Gate.sub _ v₁) r₀,z.cut.ge.trans (col.mp v₁).2⟩
    exact z.fresh _ t₀ _ a₂ (fun y => r.not_gt (row.mp (Gate.sub _ y)).1) (chief_family a₂)
  have y := New.firmData g.firm g.fit (mem_filter.mpr ⟨chief_mem a₂,l⟩)
  rw [y.cells,w₁.eq a₀ h,(g.firm.same _ v₁ _ a₂ (chief_family a₂)).2 _ (w₁.mem h)]

theorem joined (e : Adds b D c D') (d₀ : Division b d)
    (g : Diagonal b D d (sens.value x₀)) (h : Link b₀ c D' (extent b) v) :
    Diagonal c D' (enlarged d (extent c)) ((combine sens).value (view x₀ (extent b) b₀ v)) := by
  intro j l i y k z t₁
  obtain ⟨y₁,y₂,y₃⟩ := mem_pane.mp y
  obtain ⟨z₁,z₂,z₃⟩ := mem_pane.mp z
  change j < d.1+1 at l
  rw [small_bar (Nat.le_of_lt_succ l)] at y₂ z₂
  change (if i < extent b then sens.value x₀ i k else WP.vec (v (chief b₀ i)) k) = _
  split
  · next a₂ =>
    have j₁ : j < d.1 := by
      by_contra! e₀
      have y₀ := d₀.mono e₀ (Nat.le_of_lt_succ l)
      exact a₂.not_ge (d₀.top.ge.trans (y₀.trans y₂))
    rw [small_bar (Nat.succ_le_of_lt j₁)] at y₃ z₃
    have u₁ := e.low _ y₁ a₂
    have u₂ := e.low _ z₁ (t₁.trans a₂)
    have w₁ := col.mpr ⟨u₁,(d₀.low j₁.le).trans y₂⟩
    exact (g _ j₁ _ (mem_pane.mpr ⟨u₁,y₂,y₃⟩) _ (mem_pane.mpr ⟨u₂,z₂,z₃⟩) t₁).trans
      (e.values _ w₁ _ u₂).symm
  next a₂ =>
    exact h.get _ (col.mpr ⟨y₁,e.cut.le.trans (e.sources_le.trans (le_of_not_gt a₂))⟩)
      (le_of_not_gt a₂) _ z₁
end Horizon

end NR15.Gate
