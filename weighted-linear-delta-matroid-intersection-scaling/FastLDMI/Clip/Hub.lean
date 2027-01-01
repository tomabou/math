import FastLDMI.Tier.Limited.Through
import FastLDMI.Rebuild.Run

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Table
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B L M : Matrix V V K} {D J : Finset V} {h i k : V}
  {f z : V → K} {a c : K} {P : Rep V K} {x v : H V → K}
  {U R : Change V K} {q r s : V → ℤ} {l : ℤ}
  {S T : Table V K} {X : Prop}

namespace Rise
variable (o : Rise S D h l)
include o

theorem clipped (y : Up S T D R X) (p : Projects T.map M)
    (e : S.map = screen L A) (w : IsUnit L.det) (u : Alt A)
    (b : Border A D (L h) z a) (n : z ≠ 0 ∨ a ≠ 0)
    (j : Pivots T.q (covector M D (physicalVec A (L h) z a)) k) :
    let v := trimFan T.q k l (divided k (covector M D (physicalVec A (L h) z a)))
    let W := T.act (basis (fan k v))
    Up (S.rise h l) (W.rise k l) D (basis (fan k v) * R)
      (X ∧ W.Ordinary ∧ (W.rise k l).Good k) := by
  obtain ⟨J,i,t,d,along⟩ := o.chart
  rw [state,e] at t along
  have g : BranchChart A L D J h i := ⟨w,u,d,t⟩
  have c := y.rel.coord
  rw [e] at c
  have m := y.rel.iso y.approx.iso o.base.iso
  have q := rebuild_hub g along o.positive.le y.approx m p c b n j
  exact (y.basis (j.ready.trim _).compatible).down (q.trim o.positive.le) o.positive o.base o.top

end Rise
end
end FastLDMI.Polar.Table
