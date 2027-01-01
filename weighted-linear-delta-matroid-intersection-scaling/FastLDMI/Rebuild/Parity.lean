import FastLDMI.Rebuild.Preserve

/-!
# Parity in the comparison between two bases of a branch

An isometry preserving both endpoint filtrations may exchange
coordinates. Its leading map preserves parity in the flat frame.
Passing to an equality layer preserves parity in either direction.
-/
open Matrix Finset
open scoped Matrix symmDiff
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R : Rep V K} {A : Change V K} {k h : V} {q s : V → ℤ} {l w : ℤ}

theorem FlatAction.count (u : FlatAction k h A) (e : Iso A) :
    Preserves (flipPrice (fun _ => 1) {k}) (flipPrice (fun _ => 1) {h}) A := by
  refine ⟨e,?_⟩
  have z (i j) : A (spot (flat k) i) (other (flat h) j) = 0 := by
    let x := Star.unitVec K (other (flat h) j)
    have a : X h x = 0 := by
      ext b
      have n : spot (flat h) b ≠ other (flat h) j := by
        by_cases f : b = h <;> by_cases d : j = h <;>
          simp [spot,other,flat,f,d] <;> grind
      simp [x,X,top,n]
    have t := u x
    rw [a,mulVec_zero] at t
    simpa [X,top,x,mulVec_single_one] using congrFun t i
  intro x y n
  rcases x with i|i <;> rcases y with j|j <;> by_cases a : i = k <;>
    by_cases b : j = h <;> try simp [price,flipPrice,a,b]
  all_goals
    exfalso
    apply n
    simpa [flat,spot,other,a,b] using z i j

theorem flat_score (h : V) (J : Finset V) :
    score (flipPrice (fun _ => 1) {h}) J =
      2 * ((J ∆ {h}).card : ℤ) - Fintype.card V := by
  rw [← count_score]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : i = h
  · subst i; by_cases b : h ∈ J <;> simp [price,spot,scale,mem_symmDiff,flipPrice,b]
  · by_cases b : i ∈ J <;> simp [price,spot,scale,mem_symmDiff,flipPrice,a,b]

theorem FlatAction.even (u : FlatAction k h A) (e : Iso A) (p : Plane P) (a : Even P) :
    Even (A*P) := by
  have s := u.count e
  obtain ⟨J,g⟩ := p.peak (flipPrice (fun _ => 1) {h})
  obtain ⟨D,z⟩ := (e.map p).peak (flipPrice (fun _ => 1) {k})
  have t := (g.bound.map p s) D z.showAt
  have r := (s.under_iff p).mp z.bound J g.showAt
  rw [flat_score,flat_score] at t r
  have f := a J g.showAt
  have x := symm_count J {h}
  have y := symm_count D {k}
  rw [card_singleton] at x y
  apply z.showAt.even (e.map p)
  omega

theorem Layer.restore_even (y : Layer P q w R) (p : Plane P) (a : Even R) : Even P := by
  obtain ⟨J,z⟩ := y.plane.chart
  exact ((y.test J).mp z).1.even p (a _ z)

theorem Along.even (d : Along q k s h l A) (w : 0 < l) (p : Plane P) (a : Even P) :
    Even (A*P) := by
  obtain ⟨_,_,x⟩ := p.layer_exists (grow s h l)
  exact (x.map d.high).restore_even (d.base.toIso.map p)
    ((d.action w).even d.high.leading.toIso x.plane (x.even a))

end FastLDMI.Polar
