import Budget

/-! # Finite grids suffice for all tests

For ease of verification we use a uniform polynomial-size grid even for
the constant-support tests. Sharper bounds in the paper reduce the
arithmetic cost. No multivariate symbolic expansion is part of the test.
-/

open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {I F : Type*} [Field F] {grid : Finset F} {S T : I → Prop}
    {x : I → F} {d : ℕ} {P : (I → F) → Prop}

def GridPoint (grid : Finset F) (T : I → Prop) (x : I → F) :=
  On T x ∧ ∀ i, T i → x i ∈ grid

def GridReach (grid : Finset F) (T : I → Prop) (P : (I → F) → Prop) :=
  ∃ x, GridPoint grid T x ∧ P x

theorem GridReach.reach (g : GridReach grid T P) : Reach T P := by
  obtain ⟨x,hx,h⟩ := g
  exact ⟨x,hx.1,h⟩

variable [Fintype I]

theorem Budget.onGrid (b : Budget d P) (big : d < grid.card) :
    Reach T P ↔ GridReach grid T P := by
  classical
  refine ⟨?_,GridReach.reach⟩
  intro h
  suffices aux : ∀ s : Finset I, ∃ x, On T x ∧ P x ∧ ∀ i ∈ s, T i → x i ∈ grid by
    obtain ⟨x,on,p,g⟩ := aux Finset.univ
    exact ⟨x,⟨on,fun i => g i (Finset.mem_univ _)⟩,p⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,on,p⟩ := h
    exact ⟨x,on,p,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,on,p,g⟩ := ih
    by_cases hi : T i
    · let z := x - axisX i (x i)
      let w := axisX i (1 : F)
      have eq : z + (x i) • w = x := by
        unfold z w
        rw [← axisX_smul,sub_add_cancel]
      obtain ⟨t,tg,pt⟩ := (b z w (x i) (by rwa [eq])).find big
      have sz : On T z := on.sub (On.axis hi _)
      have sw : On T w := On.axis hi _
      refine ⟨_,sz.add (sw.smul t),pt,?_⟩
      intro j hj sj
      by_cases ji : j = i
      · subst j
        simpa [z,w] using tg
      · have mem := (Finset.mem_insert.mp hj).resolve_left ji
        simpa [z,w,ji] using g j mem sj
    · refine ⟨x,on,p,?_⟩
      intro j hj sj
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact (hi sj).elim
      · exact g j m sj

namespace Net

abbrev scalarCost (I : Type*) [Fintype I] := dim I + (dim I+1)
abbrev rowCost (I : Type*) [Fintype I] := dim I + dim I
abbrev edgeCost (I : Type*) [Fintype I] := dim I + (dim I + (dim I + (dim I+1)))
abbrev keepCost (I : Type*) [Fintype I] :=
  Fintype.card I * scalarCost I + Fintype.card I * rowCost I
abbrev guardCost (I : Type*) [Fintype I] :=
  keepCost I + (Fintype.card I * Fintype.card I) * edgeCost I
def gridLimit (I : Type*) [Fintype I] :=
  guardCost I + edgeCost I + scalarCost I + (1 + Fintype.card I)

variable {p : Net I F} {j : I} {o k : Bool} {c : F}

theorem grid_scalar (big : gridLimit I < grid.card) :
    p.N T ↔ GridReach grid T p.ScalarTest :=
  p.budget_h.onGrid ((show scalarCost I ≤ gridLimit I by unfold gridLimit; omega).trans_lt big)

theorem grid_perturb (big : gridLimit I < grid.card) (inp : p.Inputs T) (v : Space I F) :
    ∃ c ∈ grid, c ≠ 0 ∧ ∀ i, T i → p.b i + c • v i ≠ 0 := by
  have h (i : I) : ExceptAtMost 1 (fun c : F => T i → p.b i + c • v i ≠ 0) := by
    by_cases hi : T i
    · have a : p.b i + (0 : F) • v i ≠ 0 := by
        simpa using (show p.b i ≠ 0 from inp i hi)
      exact ((Curve.affine _ _).nz a).mono fun _ h _ => h
    · exact ExceptAtMost.all fun _ t => (hi t).elim
  have u := (ExceptAtMost.ne (0 : F)).and (ExceptAtMost.finite h)
  apply u.find
  rw [Nat.mul_one]
  exact lt_of_le_of_lt (by simp only [gridLimit,edgeCost]; omega) big

variable [DecidableEq I]

theorem grid_edge (big : gridLimit I < grid.card) (i j : I) :
    p.E T i j ↔ GridReach grid T (p.EdgeTest i j) :=
  (p.budget_H i j).onGrid ((show edgeCost I ≤ gridLimit I by unfold gridLimit; omega).trans_lt big)

theorem grid_legal (big : gridLimit I < grid.card) (ready : p.Ready o S) (j : I) (k : Bool) :
    ∃ c ∈ grid, p.Legal o S j k c := by
  have h := restricted_target ready
  cases o
  · obtain ⟨c,hc,nc⟩ := (ExceptAtMost.ne (0 : F)).find
      ((show 1 ≤ gridLimit I by unfold gridLimit; omega).trans_lt big)
    exact ⟨c,hc,nc,h.1,fun he => by contradiction⟩
  · obtain ⟨c,gc,hc,b⟩ := grid_perturb big h.1 (p.C (ins j (if k then f F else e F)))
    exact ⟨c,gc,hc,b,h.2⟩

def Preserve (p : Net I F) (x : I → F) :=
  (∀ i, p.In i → p.OK x ∧ (p.move x).In i) ∧
  (∀ i, p.Out i → p.OK x ∧ (p.move x).Out i)

def Guard (p : Net I F) (x : I → F) :=
  p.Preserve x ∧ (∀ e : I × I, p.H e.1 e.2 ≠ 0 → p.EdgeTest e.1 e.2 x)

omit [Fintype I] in
theorem preserve_retain (h : p.Preserve x) : Retain p (p.move x) :=
  ⟨fun i a => (h.1 i a).2,fun i a => (h.2 i a).2⟩

omit [Fintype I] in
theorem guard_zero (p : Net I F) : p.Guard 0 := by
  simp [Guard,Preserve,EdgeTest]

theorem budget_preserve (p : Net I F) : Budget (keepCost I) p.Preserve :=
  (Budget.finite (fun i => (p.budget_b i).imp (p.In i))).and
    (Budget.finite (fun i => (p.budget_row i).imp (p.Out i)))

theorem budget_guard (p : Net I F) : Budget (guardCost I) p.Guard := by
  have b := (p.budget_preserve).and
    (Budget.finite (fun e : I × I => (p.budget_H e.1 e.2).imp (p.H e.1 e.2 ≠ 0)))
  rw [Fintype.card_prod] at b
  exact b

theorem preserve_line (big : gridLimit I < grid.card) (y : I → F)
    (p q : Net I F) (ok : q.ScalarTest y) :
    ∃ t ∈ grid, q.ScalarTest (t • y) ∧ p.Preserve (t • y) := by
  have a := q.budget_h 0 y 1 (by simpa using ok)
  have b := p.budget_preserve 0 y 0 (by simpa using p.guard_zero.1)
  simp only [zero_add] at a b
  exact (a.and b).find (lt_of_le_of_lt (by unfold gridLimit guardCost scalarCost; omega) big)

theorem grid_probe (big : gridLimit I < grid.card)
    (zero : ¬ p.N (p.liveSet o S)) (absent : ¬ p.Live o j)
    (hc : c ≠ 0) (sx : On (p.liveSet o S) x)
    (test : (p.probe o j k c).ScalarTest x) :
    ∃ t ∈ grid, On (p.liveSet o S) (t • x) ∧ p.OK (t • x) ∧ p.h (t • x) = 0 ∧
      Retain p (p.move (t • x)) ∧ (p.move (t • x)).Live o j ∧
      (p.N S ↔ (p.move (t • x)).N S) := by
  obtain ⟨t,tg,ht,hr⟩ := preserve_line big x p _ test
  have on := sx.smul t
  obtain ⟨ok,nz⟩ := (probe_test zero on absent k hc).mp ht
  exact ⟨t,tg,on,ok,p.vanishes zero on ok,preserve_retain hr,live_iff.mpr ⟨k,nz⟩,
    move_correct (fun _ h => h.1) zero on ok⟩

theorem grid_guard (big : gridLimit I < grid.card)
    {i : I} (exp : p.E T i j) :
    GridReach grid T (fun x => p.Guard x ∧ p.EdgeTest i j x) := by
  have b := p.budget_guard.and (p.budget_H i j)
  apply (b.onGrid (lt_of_le_of_lt (by simp only [gridLimit,edgeCost]; omega) big)).mp
  obtain ⟨y,on,edge⟩ := exp
  have g := p.budget_guard 0 y 0 (by simpa using p.guard_zero)
  have a := p.budget_H i j 0 y 1 (by simpa using edge)
  have h : ExceptAtMost _ _ := g.and a
  obtain ⟨t,_,ht⟩ := h.find (lt_of_le_of_lt (by simp only [gridLimit,edgeCost]; omega) big)
  rw [zero_add] at ht
  exact ⟨_,on.smul t,ht⟩

end Net
end SymbolicRank

