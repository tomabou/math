import NR15.Balance.Conserve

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


theorem reached_test (h : Pair (cols b) (axis b D) x y P) (v : P ⊆ rows b) (q : i ∈ P) :
    Reached b D i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases u₀ : i < sources b
    · exact .source (v q) u₀
    have t₀ := col.mpr ⟨v q,le_of_not_gt u₀⟩
    obtain ⟨p₀,u,_,_⟩ := h.interpolate (fun _ => 1) 0 0
    have a₁ := u i (mem_inter.mpr ⟨q,t₀⟩)
    by_contra l
    have d₁ : Vanish P (axis b D i) := by
      intro j g;exact by_contra fun e => l (.step (ih _ (axis_mem e).2 g) t₀ e)
    exact zero_ne_one ((d₁.right p₀).symm.trans a₁)

theorem Settled.endpoints (g : Settled b D mask) (r : i ∈ rows (keep b mask)) (t : Tape)
    (k : ℕ) : endpoint (keep b mask) D t k i = endpoint b D t k i := by
  have e : existsAt (keep b mask) i (target t k).2 = existsAt b i (target t k).2 := by
    rw [Bool.eq_iff_iff]
    simp only [existsAt_iff,r,g.mem r,true_and];rfl
  rw [endpoint,endpoint,e];rfl

theorem Settled.same (g : Settled b D mask) (t : Tape) (j : ℕ) :
    Equivalent (keep b mask) D t b D t j := by
  intro P
  have e (u : P ⊆ rows (keep b mask)) := same_task (t:=t) (t':=t) (j:=j)
    (D:=D) (D':=D) (c:=b) u (fun _ w₂ => g.mem (u w₂)) rfl
    (fun _ l _ _ v => g.eq l (u v)) (fun k _ h => g.endpoints (u h) _ k) rfl
  constructor
  · exact fun ⟨a₁,v⟩ => ⟨fun _ h => g.mem (a₁ h),(e a₁).mp v⟩
  rintro ⟨a₁,v⟩
  have r : P ⊆ rows (keep b mask) := fun _ h => g.row_iff.mpr (reached_test v a₁ h)
  exact ⟨r,(e r).mpr v⟩

theorem Chosen.raw {o₀ : Verdict} (g : Chosen (keep b mask) D t P i o₀)
    (z : Settled b D mask) : Chosen b D t P i o₀ := by
  refine ⟨?_,g.result,g.listed,g.marked⟩
  rcases g.correct with ⟨h₁,h₂,m⟩ | ⟨j,l,r,d₀,v⟩
  · exact Or.inl ⟨h₁,h₂,fun k w₁ => (z.same _ _).deny (m k w₁)⟩
  exact Or.inr ⟨j,l,r,fun k w₁ => (z.same _ _).deny (d₀ k w₁),(z.same _ _).best v⟩


end NR15.Gate
