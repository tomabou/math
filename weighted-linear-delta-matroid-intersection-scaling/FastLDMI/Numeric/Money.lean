import FastLDMI.Numeric.Events

/-!
# Effects on the dual potential

Common widths have their exact price bill. The special operation of
rule 3 preserves the potential, even after maximal consumption. It can
therefore be put at a restart boundary with no observation.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric

open Scaling

variable {T V I K : Type} {B C : Tree T V} {x y : Face T I K}
  {b : I → ℤ} {P : Finset V} {w : V → ℕ} {v : V}

theorem Face.snap_eq (eq : B.Equivalent C x.chart.live) : x.snap C = x.snap B := by
  simp only [snap,eq.lengths]

theorem Face.raise_gain [DecidableEq V] (x : Face T I K) (b : I → ℤ)
    (balance : (∑ i ∈ x.chart.live, w (B.pos i)) + (B.shorten w).lengthSum =
      B.lengthSum + B.gain w x.chart.live) :
    ((x.raise (B.prices w)).snap (B.shorten w)).potential b =
      (x.snap B).potential b + (B.gain w x.chart.live : ℤ) := by
  change (x.snap B).paid b + (∑ i ∈ x.chart.live, (x.chart.price i + (w (B.pos i) : ℤ))) +
      ((B.shorten w).lengthSum : ℤ) = (x.snap B).paid b +
      (∑ i ∈ x.chart.live, x.chart.price i) + (B.lengthSum : ℤ) + _
  rw [sum_add_distrib,← Nat.cast_sum]
  omega

variable [Fintype T] [Fintype I] [Field K] [DecidableEq T] [DecidableEq I]
    [DecidableEq V] {A : Mat (Axes T I) K} {r : Rule} {h : ℕ}
    {size : V → ℕ} {order : List V} {c : Option ℕ}

theorem common_bill (b : I → ℤ) (sh : B.Shape)
    (sel : B.Selection x.chart.live h size r P)
    (wd : B.Width x.chart P false (B.limit c order) w) (all : ∀ e, e ∈ order)
    (common : r ≠ .individual) (hv : v ∈ P) :
    Snapshot.Interval b (x.snap B) ((x.raise (B.prices w)).snap (B.shorten w))
      (Bill.zero.move x.chart.live.card (w v) (B.gain w x.chart.live)) := by
  have balance := sel.balance wd sh (wd.legal all sel.independent)
  refine .move (y:=(x.raise (B.prices w)).snap (B.shorten w)) rfl rfl rfl ?_
    (x.raise_gain b balance) (sel.rent wd rfl common hv) (.empty _)
  intro i _
  change x.chart.price i + (w (B.pos i) : ℤ) ≤ x.chart.price i + (w v : ℤ)
  by_cases hp : B.pos i ∈ P
  · rw [wd.shared rfl _ hp _ hv]
  · rw [wd.off _ hp]
    omega

/-- Everything needed for the caller when the rule-3 request succeeds.
The witness chart and exchange are confined to the proof. -/
theorem individual_boundary (a : Valid A b B x)
    (sel : B.Selection x.chart.live h size .individual P)
    (wd : B.Width x.chart P true (B.limit none order) w) (all : ∀ e, e ∈ order)
    (mx : (x.raise (B.prices w)).Maximum y)
    (eq : C = (B.shorten w).normalize y.chart.live order) :
    Valid A b C y ∧ y.chart.stopped ∧ y.chart.live ⊆ x.chart.live ∧
      16*C.verts.card ≤ 15*B.verts.card ∧
      y.marks = x.marks ∧ (y.snap C).potential b = (x.snap B).potential b := by
  subst C
  have v := a.raise all sel.independent wd
  obtain ⟨M,t,d,step,maximal,rfl⟩ := mx
  have f := v.pivot step
  have norm := Tree.normalized f.shape f.odd all
  refine ⟨f.shift norm.kept,step.stopped_of_max maximal,sdiff_subset,
    sel.contract a.shape wd v.lower step maximal norm,rfl,?_⟩
  rw [Face.snap_eq norm.kept.equiv]
  have eq := (v.pivot_bill step).potential_eq
  have balance := sel.balance wd a.shape (wd.legal all sel.independent)
  have rise := x.raise_gain b balance
  rw [sel.no_gain wd rfl] at rise
  simp only [Bill.zero,Nat.cast_zero,add_zero,mul_zero,sub_zero] at eq rise
  exact eq.trans rise

end FastLDMI.Numeric
