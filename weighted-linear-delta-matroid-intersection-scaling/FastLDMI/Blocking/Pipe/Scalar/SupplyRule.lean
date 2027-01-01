import FastLDMI.Blocking.Pipe.Scalar.Supplied

/-! The instantiated DP6 kernel validates the cache service, including array writes and the linked-list control overhead. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

theorem service_rule (h : Coupon s b i j k t) (p : 0 < i) (q : 0 < j)
    (u : Buffer V W K) (a : Aperture n V W) (e : n ≤ i) (r : u.pending.length ≤ k) :
    Service.Valid (Service.mk u a s b j) t := by
  have y := (Nat.le_mul_of_pos_left j p).trans h.area
  refine ⟨q,y,?_,?_⟩
  · intro D z l
    simp only [Service.supply,Service.value,issue,(fetch_spec h p q u a z.columns e r).1]
  intro D z l
  have a₀ := (fetch_spec h p q u a z.columns e r).2
  have a₁ := install_cost z.columns (fetch s b j u a z.columns).value l
  have w : (fetch1+callWith 6+callWith 3+
      (install z.columns (fetch s b j u a z.columns).value l).cost+
      produce 1+100)*j ≤ 200*t*(z.size+j) := by
    have g : z.columns.length+1 ≤ z.size+j := by unfold Request.size;omega
    rw [Nat.mul_right_comm 200]
    refine Nat.mul_le_mul ?_ y
    scalar_charges
  have f := a₀.trans (Nat.mul_le_mul_left (225500*t)
    (show z.columns.length+j ≤ z.size+j by unfold Request.size;omega))
  simp only [Service.supply,issue]
  have z₀ := Nat.add_le_add f w
  rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul] at z₀
  refine le_trans ?_ (z₀.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 225500+200 ≤ 226000))))
  exact le_of_eq (by ring)

def columnService (x : Curve.Schedule) (d : Curve.Sizes) (u : Buffer V W K) 
    (a : Aperture n V W) := Service.mk u a x.seeds.columns x.base d.bulk

theorem Rates.service (h : Rates x C d) (u : Buffer V W K) (a : Aperture n V W)
    (e : n ≤ d.capacity) (r : u.pending.length ≤ d.globalRank) :
    Service.Valid (columnService x d u a) (columnCost x C) := by
  have l : 0 < d.capacity := by
    rw [←h.area]
    have b := h.shape.positive
    have t := h.shape.successesPos
    have k := h.shape.top
    unfold columnCalls
    positivity
  exact service_rule h.columns.ticket l h.shape.positive u a e r

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
