import NR15.Alight.Sum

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

abbrev Result := Mem Bool × Mem ℕ
def finish (b : Board) (r K : Mem ℕ) : Result :=
  (tab false (extent b) fun i => active b i &&
    (decide (i < sources b) || decide (0 < K (seed r i))),
   tab 0 (extent b) fun i => K (seed r i))

structure Complete (b : Board) (D : Factors F) (z : Result) : Prop where
  live : Settled b D z.1
  tip : ∀ i ∈ cols b, z.2 i = Alight.tip b D i

theorem finished (z : Firm b D) (g : Passed b D (extent b) K) :
    Complete b D (finish b (marks b) K) := by
  have eq (i) (v : i ∈ cols b) : K (seed (marks b) i) = tip b D i :=
    (g _ (chief_mem v) (in_sites (chief_mem v))).trans
      (z.copies ((origin b).mem _ v) v (chief_family v)).2
  constructor
  · intro i
    by_cases l : i < extent b
    · simp only [finish,tab_in _ _ l,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨x,m⟩
        have r₁ := row.mpr ⟨l,x⟩
        by_cases u : i < sources b
        · exact .source r₁ u
        have p₀ := col.mpr ⟨r₁,le_of_not_gt u⟩
        rw [eq _ p₀,tip_iff p₀] at m
        exact m.resolve_left u
      intro v
      refine ⟨(row.mp v.member).2,or_iff_not_imp_left.mpr (fun x => ?_)⟩
      have p₀ := col.mpr ⟨v.member,le_of_not_gt x⟩
      rw [eq _ p₀,tip_iff p₀];exact v
    simp only [finish,tab_out _ _ (le_of_not_gt l)]
    exact iff_of_false Bool.false_ne_true (fun a => l (row.mp a.member).1)
  intro i v
  simp only [finish,tab_in _ _ (row.mp (Gate.sub _ v)).1]
  exact eq _ v

theorem quick_finish :
    Quick F (fun v : Board × Mem ℕ × Mem ℕ => extent v.1)
      (fun v => finish v.1 v.2.1 v.2.2) := by
  let n := fun v : Board × Mem ℕ × Mem ℕ => extent v.1
  exact (tab_quick (n:=n) (z:=fun _ => false) (f:=fun z =>
        active z.1.1 z.2 && (decide (z.2 < sources z.1.1) ||
        decide (0 < z.1.2.2 (seed z.1.2.1 z.2)))) (by unfold n;circuit) (by circuit) (by circuit)).pair
    (tab_quick (n:=n) (z:=fun _ => 0) (f:=fun z => z.1.2.2 (seed z.1.2.1 z.2))
      (by unfold n;circuit) (by circuit) (by circuit))

def volumeAll (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (d : Split) :=
  volume f b D w (sites b) d.1
def bill (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (d : Split) (τ : ℝ) :=
  fare f (volumeAll f b D w d) d.1 τ + 1

theorem Works.all (z : Works f₀ b D w δ k τ sens x₀) (v₁ : Division b d)
    (a₁ : Strip b D d (sens.value x₀)) :
    ∃ K, run sens δ k (program f₀ b D x₀ w d) K (bill f₀ b D w d τ) ∧
      Complete b D (finish b (marks b) K) := by
  obtain ⟨M,h₁,q⟩ := z.prefix v₁ a₁ (le_refl _)
  rw [v₁.top] at q
  have e : beforeCut b (bar d d.1) = sites b :=
    filter_eq_self.mpr fun _ v => v₁.top.symm ▸ in_sites v
  rw [sum_eq v₁ le_rfl,e] at h₁
  have p₀ := zero_le_one.trans z.fees.base
  refine ⟨M,⟨?_,_,_,h₁,le_rfl,decide_eq_false (lt_irrefl d.1),le_rfl⟩,
    finished z.close.firm q⟩
  unfold bill fare
  exact le_add_of_nonneg_left (by positivity)

end Alight
end NR15.Gate
