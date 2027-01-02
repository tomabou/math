import NR15.Alight.Raw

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


def Tips (b : Board) (D : Factors F) (w : Mem ℕ) := ∀ i ∈ cols b, w i = tip b D i
structure Archive (b : Board) (D : Factors F) (a : Tags) : Prop where
  live : Legal b D
  saved : Saved b D a.1
  recorded : Tips b D a.2

theorem Legal.reached (z : Legal b D) (v : i ∈ rows b) : Reached b D i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases r : i < sources b
    · exact .source v r
    have y := col.mpr ⟨v,le_of_not_gt r⟩
    obtain ⟨j,m,t₀⟩ := z.live _ y
    exact .step (ih _ (axis_mem t₀).2 m) y t₀

theorem Legal.firm (z : Legal b D) : Firm b D := ⟨z.pure,z.same⟩
theorem Legal.final (z : Legal b D) (v : i ∈ cols b) :
    EndAt (rows b) (axis b D i) (tip b D i) := by
  exact ⟨fun m => ⟨(tip_lit m).1.member,(tip_lit m).2⟩,fun j g u =>
    by_contra fun e => u.not_gt (lit_tip ⟨z.reached g,e⟩)⟩

theorem end_unique {a : Col F} (u : EndAt S a i) (v : EndAt S a j) : i = j := by
  rcases lt_trichotomy i j with z|z|z
  · obtain ⟨y,q⟩ := v.1 (by omega)
    exact (q (u.2 _ y (by omega))).elim
  · exact z
  obtain ⟨y,q⟩ := u.1 (by omega)
  exact (q (v.2 _ y (by omega))).elim

theorem Legal.record (z : Legal b D) (h : ∀ i ∈ cols b, EndAt (rows b) (axis b D i) (w i)) :
    Tips b D w := fun _ v => end_unique (h _ v) (z.final v)

theorem Archive.known (z : Archive b D a) : Stored b D a := by
  refine z.saved.stored ?_
  intro i v
  rw [z.recorded i v];exact z.live.final v

theorem Moves.firm (z : Moves b D c D' x y P E B Y) : Firm c D' :=
  ⟨z.monochrome,fun i g j v e => ⟨(z.consistent i g j v e).1,z.same i g j v e⟩⟩

theorem Moves.archive (z : Moves b D c D' x y P E B Y) (q : Ruled p T P (i+1) r₀)
    (w₀ : Complete c D' q₀)
    (v : x = leftOf b D t i) (u₀ : y = rightOf b D t i) :
    let m := restore u (keep c q₀.1) r₀.2
    Archive (keep c q₀.1) D' (m,q₀.2) ∧ Potential b a.1 t (keep c q₀.1) m P T := by
  subst x;subst y
  obtain ⟨w₁,w₂⟩ := q.moved z w₀.live
  have h := z.ok w₀.live
  exact ⟨⟨h,w₁,h.record (fun _ v => w₀.row v)⟩,w₂⟩


end NR15.Gate
