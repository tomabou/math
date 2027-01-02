import NR15.Horizon.Shorten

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

theorem Fit.restrict (z : Fit N Q c) (g : rows b ⊆ rows c) (x : extent b ≤ extent c)
    (l : sources b ≤ extent b) (e : ∀ i ∈ rows b, hue b i = hue c i) :
    Fit N Q b := by
  refine ⟨z.short,x.trans z.bound,le_trans (card_le_card ?_) z.black,l⟩
  intro i r;obtain ⟨v,u⟩ := mem_dark.mp r
  exact mem_dark.mpr ⟨g v,(e i v).symm.trans u⟩

theorem Fit.trim (z : Fit N Q c) (g : Settled c D mask) : Fit N Q (keep c mask) :=
  z.restrict (fun _ v => g.mem v) le_rfl z.sub (fun _ _ => rfl)

theorem Ready.trim (g : Ready c D t) (z : Settled c D mask) : Ready (keep c mask) D t := by
  refine ⟨?_,g.small⟩
  intro j l i v h
  rw [z.endpoints v] at h
  exact g.pure _ l _ (z.mem v) h

namespace Crop

theorem accurate (h : New.Accurate u c D) (l : sources c ≤ m) (r : m ≤ extent c) :
    New.Accurate u (crop c m) D := by
  refine ⟨firm r h.firm,h.fit.restrict (fun _ v => ((in_row r).mp v).1) r l (fun _ _ => rfl),
    le_trans (card_le_card ?_) h.sites,h.height⟩
  intro i v;obtain ⟨y,g⟩ := mem_dark.mp v
  exact mem_dark.mpr ⟨((site r).mp y).1,g⟩

theorem ready (g : Ready c D t) (r : m ≤ extent c) (l : n ≤ size t)
    (e : ∀ i < k, (trial t i).2.1 < n ∧ (trial t i).2.2 < n) :
    Ready (crop c m) D (strip t n k) := by
  refine ⟨?_,e⟩
  intro j q i v h
  change endpoint (crop c m) D t j i ≠ _ at h
  rw [ep r v] at h
  exact g.pure _ (lt_of_lt_of_le q l) _ ((in_row r).mp v).1 h

theorem shrinks (g : Adds b D c D') (h : Legal b D) : Shrinks c D' b D :=
  ⟨g.sub,g.cut.symm,h,fun i v => (g.output _ v).symm,fun i v => (g.input _ v).symm,
    fun _ u _ v => (g.copies _ u _ v).symm,fun _ x _ l => (g.values _ x _ l).symm⟩

theorem same (e : m ≤ extent c)
    (p₀ : ∀ k ∈ rows c, m ≤ k → leftOf c D t i k = 0 ∧ rightOf c D t i k = 0) :
    Equivalent (crop c m) D (strip t n r) c D t i := by
  intro P
  have s (v : P ⊆ rows (crop c m)) : P ⊆ rows c := fun _ r => ((in_row e).mp (v r)).1
  have f (v : P ⊆ rows (crop c m)) :=
    same_task (t:=strip t n r) (t':=t) (D:=D) (D':=D) (j:=i) v (s v) rfl
      (fun _ g _ _ y => axis_eq e g (v y)) (fun _ _ y => ep (t:=t) e (v y)) rfl
  constructor
  · exact fun ⟨u,z⟩ => ⟨s u,(f u).mp z⟩
  rintro ⟨u,z⟩
  have y := Pair.below z (triangle c D) u p₀
  have v : P ⊆ rows (crop c m) := fun _ q => (in_row e).mpr ⟨u q,y _ q⟩
  exact ⟨v,(f v).mpr z⟩
end Crop

end NR15.Gate
