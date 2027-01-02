import NR15.Gather.Target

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

def chargeAt (t : Tape) (β : Bool) := colored (color t) (range (size t)) β

theorem extra_eq (p : Design u b D t d a) (β : Bool) :
    (extra p.model (ticketSet b t) β).card = (chargeAt t β).card := by
  have h : extra p.model (ticketSet b t) β = (chargeAt t β).image (slot b) := by
    ext i
    simp only [Wire.extra,mem_colored,ticket,mem_image,chargeAt,mem_range]
    constructor
    · rintro ⟨⟨j,g,rfl⟩,v⟩
      exact ⟨j,⟨g,fun y => (p.termInk g).symm.trans (v y)⟩,rfl⟩
    rintro ⟨j,⟨g,v⟩,rfl⟩
    exact ⟨⟨j,g,rfl⟩,fun y => (p.termInk g).trans (v y)⟩
  rw [h,card_image_of_injective]
  exact fun _ _ e => Nat.add_left_cancel e

theorem volume_le (p : Design u b D t d a) (β : Bool) :
    rates (request u b t) β ≤ (chargeAt t β).card := by
  rw [← extra_eq p]
  apply card_le_card
  intro i h
  obtain ⟨x,y,z⟩ := mem_indices.mp h
  have w : i < tall u := x
  have y₀ : tab false (tall u) (wantedAt b t) i = true := y
  rw [tab_in _ _ w] at y₀
  exact mem_colored.mpr ⟨wantedAt_iff.mp y₀,fun a => z.trans a⟩

def weight (u : Spec) (T : Caps) (τ : ℝ) :=
  256*((bulk u:ℝ) + volume T (span u))*τ

theorem weight_le {m : Bool → ℕ} (h : ∀ β, m β ≤ (T β).card) (u : Spec) (s : 0 ≤ τ) :
    credit u m τ ≤ weight u T τ := by
  unfold credit weight volume span
  simp only [Nat.cast_add,Nat.cast_mul,spanAt,Bool.false_eq_true,ite_true,ite_false]
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (h true))
    (show (0:ℝ) ≤ tall u by positivity)
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (h false))
    (show (0:ℝ) ≤ short u by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [a,b]) s

theorem weight_floor (e : Rates u D δ k τ) (T : Caps) :
    2*(tall u:ℝ) ≤ weight u T τ := by
  have h : (tall u:ℝ) ≤ bulk u := Nat.cast_le.mpr e.frame.batch_le
  have g : (bulk u:ℝ) ≤ bulk u*τ := e.frame.boost
  have w : 0 ≤ τ := zero_le_one.trans e.frame.one
  unfold weight
  linarith only [h,g,Nat.cast_nonneg (α:=ℝ) (tall u),
    show 0 ≤ (volume T (span u):ℝ)*τ by positivity]

theorem funded (_p : Design u b D t d a) (e : Rates u D δ k τ) :
    Fits k δ (terms u b D t) (credit u (rates (request u b t)) τ) :=
  price_le e _ (padded _ _ _) le_rfl

end Gather
end NR15.Gate
