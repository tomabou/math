import NR15.Alight.Step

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

abbrev Program (F X : Type) := ((Fees × Layout) × Factors F × X) × Split
def program (f : Fees) (b : Board) (D : Factors F) (x : X) (w : Mem ℕ) (d : Split) :
    Program F X := (((f,map b w),D,x),d)
abbrev State (F X : Type) := Program F X × ℕ × Mem ℕ
def more (v : State F X) := decide (v.2.1 < v.1.2.1)
def input (v : State F X) : Raw F X × ℕ :=
  ((v.1.1,bar v.1.2 v.2.1,v.2.2),bar v.1.2 (v.2.1+1))
def advance (v : State F X) (m : Mem ℕ) : State F X := (v.1,v.2.1+1,m)
def clock (sens : Sensor F X) (δ : ℝ) (k : ℕ) : Row (State F X) (State F X) :=
  fun z y T => more z = true ∧ 1 ≤ T ∧ ∃ m,
    process sens δ k (input z) m T ∧ advance z m = y

def run (sens : Sensor F X) (δ : ℝ) (k : ℕ) : Row (Program F X) (Mem ℕ) :=
  fun a m T => 1 ≤ T ∧ Stopped (clock sens δ k) more ((a,0,Sponsor.blank),a.2.1) (a,a.2.1,m) T

theorem bill_clock (sens : Sensor F X) (a₁ : 0 < δ) (k : ℕ) :
    Bill F (clock sens δ k) := by
  apply Bill.uniform
  intro I a m T q
  have b₀ : Budget T := fun i => (q i).2.1
  choose r v l using fun i => (q i).2.2
  have p₀ := (show Fixed F (@input F X) by circuit).paid a b₀
  have e := Paid.input.pair (p₀.seq ((bill_process sens a₁ k).paid v))
  exact (e.thenFixed (show Fixed F (fun z : State F X × Mem ℕ => advance z.1 z.2) by circuit)
    b₀).congr l

theorem bill_run (sens : Sensor F X) (a₁ : 0 < δ) (k : ℕ) :
    Bill F (run sens δ k) := by
  apply Bill.uniform
  intro I a m T q
  have c := (bill_clock sens a₁ k).stop (by circuit) (fun y => ⟨y.1,y.2.1⟩)
  have z : Fixed F (fun v : Program F X => ((v,0,Sponsor.blank),v.2.1)) := by circuit
  exact Paid.snd (Paid.snd ((z.paid a (fun i => (q i).1)).seq (c.paid fun i => (q i).2)))

def Strip (b : Board) (D : Factors F) (d : Split) (C : Columns F) :=
  ∀ j < d.1, Shown b D (bar d j) (bar d (j+1)) C

def sum (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (d : Split) (τ : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, cost f b D w (bar d j) (bar d (j+1)) τ

theorem Works.prefix (z : Works f₀ b D w δ k τ sens x₀) (v₁ : Division b d)
    (a₁ : Strip b D d (sens.value x₀)) (u₀ : n ≤ d.1) :
    let p₀ := program f₀ b D x₀ w d
    ∃ K, Walk (clock sens δ k) (p₀,0,Sponsor.blank) (p₀,n,K) (sum f₀ b D w d τ n) n ∧
      Passed b D (bar d n) K := by
  intro p₀
  induction n with
  | zero =>
    refine ⟨Sponsor.blank,by simpa only [sum,sum_range_zero] using Walk.nil (p:=clock sens δ k) (p₀,0,Sponsor.blank),?_⟩
    intro i u l₀
    rw [v₁.bottom] at l₀
    exact (l₀.not_ge (col.mp (sites_col u)).2).elim
  | succ n ih =>
    obtain ⟨K,r₁,g⟩ := ih (Nat.le_of_succ_le u₀)
    have seg : Segment b (bar d n) (bar d (n+1)) :=
      ⟨v₁.low (Nat.le_of_succ_le u₀),v₁.step _ u₀,v₁.high u₀⟩
    obtain ⟨L,v₀,c⟩ := z.enumerate seg (a₁ _ u₀) g
    have p : 1 ≤ cost f₀ b D w (bar d n) (bar d (n+1)) τ :=
      le_trans (le_add_of_nonneg_left (by positivity)) v₀.1
    refine ⟨L,?_,c⟩
    rw [sum,sum_range_succ]
    exact r₁.trans (Walk.one (y:=(p₀,n+1,L)) ⟨decide_eq_true u₀,p,L,v₀,rfl⟩)

end Alight
end NR15.Gate
