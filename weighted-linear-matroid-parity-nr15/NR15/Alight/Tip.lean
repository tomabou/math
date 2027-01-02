import NR15.Alight.Index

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

open scoped Classical

def Lit (b : Board) (D : Factors F) (j i : ℕ) :=
  Reached b D i ∧ axis b D j i ≠ 0

def tip (b : Board) (D : Factors F) (j : ℕ) :=
  Run.seek (fun v : Unit × ℕ => decide (Lit b D j v.2)) () (extent b)

theorem tip_lit (v : 0 < tip b D j) : Lit b D j (tip b D j-1) :=
  of_decide_eq_true ((seek_spec (fun v : Unit × ℕ => decide (Lit b D j v.2)) () (extent b)).1 v)

theorem lit_tip (v : Lit b D j i) : i < tip b D j :=
  (seek_spec (fun v : Unit × ℕ => decide (Lit b D j v.2)) () (extent b)).2
    i (row.mp v.1.member).1 (decide_eq_true v)

theorem tip_iff (v : j ∈ cols b) : 0 < tip b D j ↔ Reached b D j := by
  constructor
  · intro a
    have f := tip_lit a
    exact .step f.1 v f.2
  intro g
  obtain ⟨i,h,l⟩ := g.witness v
  exact (Nat.zero_le _).trans_lt (lit_tip ⟨h,l⟩)

theorem tip_le (b : Board) (D : Factors F) (j : ℕ) : tip b D j ≤ j := by
  by_contra! g
  have h := (axis_mem (tip_lit ((Nat.zero_le _).trans_lt g)).2).2
  omega

def upper (b : Board) (D : Factors F) (w : Mem ℕ) :=
  ∀ j ∈ cols b, tip b D j ≤ w j ∧ w j ≤ j

structure Firm (b : Board) (D : Factors F) : Prop where
  pure : Bipartite (rows b) (cols b) (axis b D) (hue b) (ink b)
  same : ∀ i ∈ cols b, ∀ j ∈ cols b, family b i = family b j →
    ink b i = ink b j ∧ ∀ k ∈ rows b, axis b D i k = axis b D j k

theorem Firm.copies (g : Firm b D) (u : i ∈ cols b) (v : j ∈ cols b)
    (m : family b i = family b j) :
    ink b i = ink b j ∧ tip b D i = tip b D j := by
  obtain ⟨y,p⟩ := g.same _ u _ v m
  refine ⟨y,?_⟩
  have h : Lit b D i = Lit b D j := by
    funext k
    unfold Lit
    exact propext (and_congr_right (fun w => by rw [p _ w.member]))
  rw [tip,tip,h]

theorem Firm.alias (g : Firm b D) (u : i ∈ cols b) :
    ink b (chief b i) = ink b i ∧ (Reached b D (chief b i) ↔ Reached b D i) := by
  have m := (origin b).mem _ u
  obtain ⟨h,p⟩ := g.copies m u (chief_family u)
  rw [← tip_iff u,← tip_iff m,p];simp [h]

theorem spot_in (z : k < cutoff b w j) :
    spot b w j k ∈ region b 0 (w j) (ink b j) := by
  have l : cutoff b w j - (k+1) < cutoff b w j := by omega
  have g := l.trans_le (count_bound b (w j) (ink b j))
  have h := section_iff.mp ((listing ..).atIndex g)
  exact section_iff.mpr ⟨h.1,(rank_spec g).mp l,h.2.2⟩

theorem spot_count (z : k < cutoff b w j) :
    countAt b (spot b w j k + 1) (ink b j) + k = cutoff b w j := by
  let d₀ := cutoff b w j - (k+1)
  let z₀ := seq b (ink b j)
  have l : d₀ < cutoff b w j := by unfold d₀;omega
  have g : d₀ < z₀.1 := l.trans_le (count_bound b (w j) (ink b j))
  let i := spot b w j k
  have a : d₀ < countAt b (i+1) (ink b j) := (rank_spec g).mpr (Nat.lt_succ_self i)
  have c := count_bound b (i+1) (ink b j)
  have u : countAt b (i+1) (ink b j) ≤ d₀+1 := by
    by_contra! t
    have e := t.trans_le c
    have f := (rank_spec (i:=i+1) e).mp t
    have y : i < z₀.2 (d₀+1) := (listing ..).order d₀ _ (Nat.lt_succ_self _) e
    exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ f)) y
  change countAt b (i+1) _ + _ = _
  unfold d₀ at a u;omega

end Alight
end NR15.Gate
