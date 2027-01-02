import NR15.Tier.StudySeparate
/-! No label is lost at the equality block. A separating row for
the full physical coefficient can be transported until the first price
reachable by it; the row restricted to that price is still separating. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Witness.Endpoint.Feedback
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags

variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
variable (f : e.Feedback)

theorem coincides {key : Selection t.pairs → ℤ}
    (inj : Function.Injective key)
    (h : ∀ J K, key J < key K → charge t x J ≤ charge t x K) :
    greedy F f.shown key = greedy F f.trueCol key := by
  apply Set.Subset.antisymm (f.subset h)
  intro J hj
  obtain ⟨c,s,qu⟩ := exposed.mp hj
  have u : c ≠ 0 := by rintro rfl;exact s (zero_dotProduct _)
  obtain ⟨z,r,w,q,g⟩ := e.rows _ u
  have m (K) : z ⬝ᵥ f.termCol K = c ⬝ᵥ f.trueCol K := by
    rw [← w]
    exact f.actual K z
  have ny : read e.d.u z ⬝ᵥ f.trueCol J ≠ 0 := by rwa [w]
  have pm := @prices F _ _ t x b a e f z (charge t x J)
  have hv := pm.mpr ⟨J,rfl,ny⟩
  have d := g (charge t x J) hv
  obtain ⟨K,rk,p⟩ := (@prices F _ _ t x b a e f z r).mp d.1
  rw [w] at p
  have l : charge t x J ≤ r := by
    rw [rk]
    rcases lt_trichotomy (key J) (key K) with v|v|v
    · exact h _ _ v
    · rw [inj v]
    exact False.elim (p (qu K v))
  have rj := le_antisymm (d.2 _ hv) l
  apply exposed.mpr
  refine ⟨shadeRow (rates (b:=b) (a:=a)) (-(r+gauge (t:=t) (x:=x) (a:=a))) z,?_,?_⟩
  · rw [(f.bid q J).2,ite_eq_left rj,m]
    exact s
  intro L kl
  rw [(f.bid q L).2,m,qu L kl,ite_self]

end NR15.Tier.Study.Witness.Endpoint.Feedback
