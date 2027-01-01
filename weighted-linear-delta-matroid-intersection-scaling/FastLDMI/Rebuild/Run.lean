import FastLDMI.Rebuild.Up

/-!
# Branch and root rules for rebuilding a forest
-/
open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Table
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B L M : Matrix V V K} {D J : Finset V} {h i k : V}
  {f z : V → K} {a c : K} {P : Rep V K} {x v : H V → K}
  {U R : Change V K} {q r s : V → ℤ} {l : ℤ}
  {S T : Table V K} {X : Prop}

structure Rise (S : Table V K) (D : Finset V) (h : V) (l : ℤ) : Prop where
  positive : 0 < l
  base : S.Ordinary
  top : (S.rise h l).Good h
  tight : (S.rise h l).Attains D

namespace Rise
variable (o : Rise S D h l)
include o

theorem chart : ∃ J i, Shows (S.state D) J ∧ Single h J i ∧
    Along (flipPrice S.q J) i S.q h l (straight (S.state D) J) :=
  o.tight.chart o.base o.positive

theorem bordered (e : S.map = screen L A) (w : IsUnit L.det) (u : Alt A) :
    BorderedLine A D (L h) := by
  obtain ⟨J,i,t,d,_⟩ := o.chart
  rw [state,e] at t
  exact (show BranchChart A L D J h i from ⟨w,u,d,t⟩).line

theorem branch (y : Up S T D R X) (p : Projects T.map M)
    (e : S.map = screen L A) (w : IsUnit L.det) (u : Alt A)
    (b : Border A D (L h) z a) (n : z ≠ 0 ∨ a ≠ 0)
    (j : Pivots T.q (covector M D (physicalVec A (L h) z a)) k) :
    let v := divided k (covector M D (physicalVec A (L h) z a))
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
  exact (y.basis j.ready.compatible).down q o.positive o.base o.top

theorem branch_form (y : Up S T D R X) (p : Projects T.map M)
    (j : Shows (S.state D) J)
    (al : Along s i S.q h l (straight (S.state D) J))
    (f : V → K)
    (v : ∃ c : K, c ≠ 0 ∧ f = c • zBlock (straight (S.state D) J * R⁻¹) i)
    (b : Pivots T.q f k) :
    let W := T.act (basis (fan k (divided k f)))
    Up (S.rise h l) (W.rise k l) D (basis (fan k (divided k f)) * R)
      (X ∧ W.Ordinary ∧ (W.rise k l).Good k) := by
  obtain ⟨c,n,rfl⟩ := v
  rw [Pivots.scale n] at b
  simp only [divided_scale n]
  have m := y.rel.iso y.approx.iso o.base.iso
  have t := ModSlide.hub al o.positive.le (straight_graph j (o.base.plane _)) y.approx
    (sends_pivot p m y.rel.coord) b
  exact (y.basis b.ready.compatible).down t o.positive o.base o.top

end Rise

theorem Up.root (y : Up S T D R X) (p : S.Safe) (d : S.legal D) (g : Pivot A D B)
    (j : Reg A D) (z : S.fee D = 0) (u : Alt A) (w : Alt B)
    (e : IsUnit L.det) (v : IsUnit M.det)
    (s : S.map = screen L A) (t : T.map = screen M B) : X ∧ T.Safe := by
  have a := y.rel.coord
  rw [t] at a
  have f := pivot_down p d g j z u w e v s a y.approx
  exact ⟨y.finish f,y.rel.safe p f⟩

end
end FastLDMI.Polar.Table
