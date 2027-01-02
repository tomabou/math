import NR15.Horizon.Cancel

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
variable {g : Prepared u b c D D' t a₁ d sens x₀ δ k τ}
  {r₁ : j ≤ tests t + 1} {w₁ : Archive b D a}
  {p₀ : Complete (part b c a₁ j) D' z}
variable {q : Report F} {r : ℝ} {o₁ : Report F}
structure Useful (u : Spec) (b c : Board) (D D' : Factors F) (t : Tape) (a : Meter)
    (P : Finset ℕ) (i : ℕ) (q : Report F) (m : ℕ) : Prop where
  found : Gate.Found b c D' t P i q.1.1 a q.2.1.1 q.2.1.2
  target : Adds b D (current c q) D'
  shape : New.Accurate u (crop c q.2.1.1) D'
  tips : Tips (current c q) D' q.2.2.1
  link : Link (crop c q.2.1.1) (current c q) D' (extent b) q.2.2.2
  after : After u c D' t P q i m
  cost : New.stock u (crop c q.2.1.1) (extent b) ≤ aim u a t i
  reading : ∃ j ≤ tests t + 1, q.2.1.1 = cutAt b a j ∧ credit u a j ≤ aim u a t i
  refund : i = 0 → Saved b D (restore u b q.1.2) ∧ value u b D (restore u b q.1.2) = m

def Fine (u : Spec) (b c : Board) (D : Factors F) (t : Tape) (a₁ : Meter) (n : ℕ) :=
  ∀ P i v m s, Gate.Found b c D t P i v a₁ m s → n ≤ aim u a₁ t i

def status (x : Desk F X) (a : Tags) (n : ℕ) (q : Report F) : State F X :=
  ((x,a,n),true,q)
abbrev key (x : Desk F X) (a : Tags) (n : ℕ) := (x,a,n)
variable {n₁ : ℕ} {v₁ : 0 < δ}
  {e : j = pick (key (desk u b c D' t a₁ d x₀) a n₁)}

theorem Trial.completes (v : Trial g r₁ w₁ p₀ T P i r₀)
    (e : j = pick (key (desk u b c D' t a₁ d x₀) a n₁))
    (stop : i = 0 → j = tests t+1) (l : Fine u b c D' t a₁ n₁) :
    ∃ m, Useful u b c D D' t a₁ P i (report b c D' a₁ j z r₀ u) m ∧
      tally u b c a₁ t j D' T τ + pledge u τ m ≤
      capital u τ b D a + single u D' (aim u a₁ t i) τ + bonus u P τ := by
  have y := g.done r₁ p₀.live v.1 stop
  have h : credit u a₁ j ≤ aim u a₁ t i := by
    rw [e];exact (scored (key (desk u b c D' t a₁ d x₀) a n₁)).trans (l _ _ _ _ _ y)
  have p₁ := (g.adds r₁).trim w₁.live p₀.live
  by_cases d : i = 0
  · subst i
    obtain ⟨sw,fw⟩ := v.fail
    exact ⟨value u b D (next u b a r₀).1,
      ⟨y,p₁,g.actual r₁,((g.adds r₁).archive w₁ p₀).recorded,
        link (g.adds r₁) (g.actual r₁) p₀.live,fun _ k => (Nat.zero_ne_add_one _ k).elim,
        le_trans (Nat.le_add_right ..) ((g.due r₁).trans h),⟨j,r₁,rfl,h⟩,
        fun _ => ⟨sw.saved,rfl⟩⟩,
      paid_le (D:=D) (a:=a) g.rates (g.due r₁) h (fw.trans (Nat.le_add_right ..))⟩
  obtain ⟨m,w₂,r⟩ := v.paid_end h
  exact ⟨m,⟨y,p₁,g.actual r₁,((g.adds r₁).archive w₁ p₀).recorded,
    link (g.adds r₁) (g.actual r₁) p₀.live,w₂,le_trans (Nat.le_add_right ..)
      ((g.due r₁).trans h),⟨j,r₁,rfl,h⟩,fun k => (d k).elim⟩,r⟩

theorem Trial.continues (v : Trial g r₁ w₁ p₀ T P 0 r₀)
    (e : j = pick (key (desk u b c D' t a₁ d x₀) a n₁))
    (h : j < tests t + 1) :
    n₁ < space u ∧ Fine u b c D' t a₁ (2*n₁) := by
  let x := key (desk u b c D' t a₁ d x₀) a n₁
  have y : pick x ≤ tests t := by change j = pick x at e; omega
  have q₁ : tests t < budget x := Nat.lt_succ_self _
  refine ⟨(lower q₁ y).trans_le (min_le_right ..),?_⟩
  intro P i v₀ m s z
  have l : n₁ < charge u a₁ (receipt t i) := delay x rfl rfl rfl v e h z
  have r := l.trans_le (min_le_left ..);unfold aim;omega
end Horizon

end NR15.Gate
