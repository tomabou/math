import FastLDMI.Blocking.PairedRegular

/-! Capped and uncapped maximum terminal sets for alternating matrices indexed
by a marked involution. The caller provides the order and dense terminal mask.
All lookup costs in the reduction are charged in addition to the fixed solver. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Paired
open LDMI Finset MM
noncomputable section

variable {U K : Type} [DecidableEq U] [Fintype U] [Field K] [DecidableEq K]
    {A : LDMI.Mat U K} {m : U → U} {term t s B : Finset U}
    {axis : Axis U} {x y : Axes U U} {i : U}



variable {g : Kernels} {ε X Y C D E : ℝ} {cap : ℕ}

def table (axis : Axis U) (A : LDMI.Mat U K) (term : Finset U) (m : U → U) :
    Result (LDMI.Mat (Axes U U) K) :=
  AxisPivot.table (axis.sum (axis.sum axis)) (Cells.expand A term m)

def gather (axis : Axis U) (term : Finset U) (m : U → U) (t s : Finset U) :
    Result (Finset U) :=
  Cells.mask axis (Cells.gather t s term m)

def capped (g : Kernels) (axis : Axis U) (A : LDMI.Mat U K)
    (term : Finset U) (m : U → U) (cap : ℕ) :
    Result (Finset U × Finset U × ℕ) :=
  let x := table axis A term m
  let y := Fixed.solve g axis axis x.value term cap
  let z := gather axis term m y.value.1 y.value.2.1
  ⟨(y.value.1,z.value,y.value.2.2), x.cost + y.cost + z.cost + 4⟩

def maximum (g : Kernels) (axis : Axis U) (A : LDMI.Mat U K)
    (term : Finset U) (m : U → U) :=
  let y := capped g axis A term m (axis.len+1)
  (⟨y.value, y.cost+2⟩ : Result (Finset U × Finset U × ℕ))

structure Feasible (A : LDMI.Mat U K) (term : Finset U) (m : U → U)
    (out : Finset U × Finset U × ℕ) : Prop where
  regular : Reg A out.2.1
  closed : Closed term m out.2.1
  terminals : out.2.1 ∩ term = out.1
  cards : out.1.card = 2*out.2.2

def Maximal (A : LDMI.Mat U K) (term : Finset U) (m : U → U) (t : Finset U) : Prop :=
  ∀ B, Reg A B → Closed term m B → (B ∩ term).card ≤ t.card

structure Done (A : LDMI.Mat U K) (term : Finset U) (m : U → U) (cap : ℕ)
    (out : Finset U × Finset U × ℕ) : Prop extends Feasible A term m out where
  fits : out.2.2 ≤ cap
  optimal : out.2.2 < cap → Maximal A term m out.1

theorem from_fixed (h : Involution term m) {n : ℕ}
    (hy : Fixed.Done (expand A term m) term cap (t,s,n)) :
    Done A term m cap (t, support m t s, n) := by
  obtain ⟨hr,hc,ht⟩ := project h hy.regular
  refine ⟨⟨hr,hc,ht,hy.cards⟩, hy.fits, ?_⟩
  intro cheap B hB hclosed
  obtain ⟨u,hu⟩ := lift h hB hclosed
  exact hy.optimal cheap _ u inter_subset_right hu

def standardRate (Y C D E ε : ℝ) : ℝ :=
  (1000 + Fixed.finalRate Y C D E ε) * 3 ^ ((5:ℝ)/2 + 2*ε)

theorem cost_le (h : Realizes g ε X Y C D) (hE : 0 < E)
    {n : ℕ} (hn : 0 < n) {x y z w : ℕ} (hw : w ≤ 3*n)
    (hs : x + z + 6 ≤ 1000 * w^2)
    (hy : (y:ℝ) ≤ Fixed.finalRate Y C D E ε * (w:ℝ)^((5:ℝ)/2+2*ε)) :
    ((x+y+z+6:ℕ):ℝ) ≤ standardRate Y C D E ε * (n:ℝ)^((5:ℝ)/2+2*ε) := by
  let r := (5:ℝ)/2 + 2*ε
  have he := h.positive
  have hp : (w:ℝ)^r ≤ (3:ℝ)^r * (n:ℝ)^r := by
    rw [←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hw) (by unfold r; positivity)
  have hsq : (w:ℝ)^2 ≤ (3:ℝ)^r * (n:ℝ)^r := by
    by_cases hz : w=0
    · subst w; simp; positivity
    refine le_trans ?_ hp
    rw [← Real.rpow_natCast (w:ℝ) 2]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hz)
    unfold r
    norm_num; linarith
  have ht := Fixed.rate_pos h
  have ht' : 0 ≤ Fixed.finalRate Y C D E ε := by unfold Fixed.finalRate; positivity
  have hs' : (x:ℝ)+z+6 ≤ 1000 * (w:ℝ)^2 := by exact_mod_cast hs
  have hu := hy.trans (mul_le_mul_of_nonneg_left hp ht')
  push_cast
  unfold standardRate
  unfold r at hsq hu
  linarith

end
end FastLDMI.Blocking.Paired
