import NR15.Alight.Normal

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

abbrev Output (F X : Type) := Raw F X × Buckets.Table F × Buckets.Table F
def get (v : Output F X) (β : Bool) := if β then v.2.1 else v.2.2
def element (v : Output F X) (j k : ℕ) : F :=
  let β := hueAt v.1 j
  vec (get v β (addr v.1 j k / size (info v.1) β) j) (pos v.1 j k)

def prior (b : Board) (lo : ℕ) (K m : Mem ℕ) (i : ℕ) :=
  decide (i < sources b) || (decide (seed m i < lo) && decide (0 < K (seed m i)))

def answer (v : Output F X) (j k : ℕ) :=
  decide (k < index v.1 j) &&
    prior (board v.1) (cut v.1) v.1.2.2 (layout v.1).2.1.1 (pos v.1 j k) &&
    decide (element v j k ≠ 0)

def test (F X : Type) [Field F] [DecidableEq F] : Sponsor.Test F (Output F X) where
  width := fun _ => 0
  value := answer
  cell := Quick.fixed _ (by circuit)

theorem prior_reached (f₁ : Firm b D) (g : Passed b D lo K) (v : i ∈ rows b)
    (q : prior b lo K (marks b) i = true) : Reached b D i := by
  by_cases l : i < sources b
  · exact .source v l
  have y := col.mpr ⟨v,le_of_not_gt l⟩
  simp only [prior,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,l,false_or] at q
  change chief b i < lo ∧ 0 < K (chief b i) at q
  rw [g _ (chief_mem y) q.1,tip_iff ((origin b).mem _ y),(f₁.alias y).2] at q
  exact q.2

theorem hit_prior (f₁ : Firm b D) (g : Passed b D lo K)
    (h₁ : Shown b D lo hi C) (y : j ∈ scope b lo hi)
    (v : k < cutoff b w j) (z : Lit b D j (spot b w j k)) (m : wire b w lo C j k = j) :
    prior b lo K (marks b) (spot b w j k) = true := by
  let i := spot b w j k
  simp only [prior,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  change i < sources b ∨ chief b i < lo ∧ 0 < K (chief b i)
  by_cases l : i < sources b
  · exact .inl l
  have a₁ := col.mpr ⟨z.1.member,le_of_not_gt l⟩
  have a₂ : chief b i < lo := by
    by_contra! a₃
    have t₀ := (origin b).low _ a₁
    have e := a₃.trans t₀
    have r : i < j := (axis_mem z.2).2
    have b₀ : C j i ≠ 0 := ne_of_eq_of_ne (h₁ _ y _ z.1 e r) z.2
    have u : wire b w lo C j k = chief b i := by
      unfold wire;dsimp only
      apply ite_eq_left
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨v,e⟩,a₃⟩,b₀⟩
    exact (t₀.trans_lt r).ne (u.symm.trans m)
  exact .inr ⟨a₂,by rw [g _ (chief_mem a₁) a₂,tip_iff ((origin _).mem _ a₁),(f₁.alias a₁).2];exact z.1⟩

end Alight
end NR15.Gate
