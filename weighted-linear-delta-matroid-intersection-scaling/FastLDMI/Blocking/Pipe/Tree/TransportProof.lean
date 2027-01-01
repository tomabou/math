import FastLDMI.Blocking.Pipe.Tree.BoardRoom

/-! The closed search and its deterministic output agree with the ordinary query on the original finite axes. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum
namespace Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] {N k C G L p q m n r t i j w a b : ℕ}
  {A : Mat (Axes T I) K} {live S P : Finset T} {U V : Finset I}
  {F H R : Finset (Fin N)} {u v : Fin N} {tt : Axis T} {ll : Axis I}
  {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}

open Board

theorem transport_spec (a : Archive.Budget d x θ C)
    (u : LastRule (actual d) θ K (min G (2*ll.len+tt.len+1)) L)
    (b : Room d (2*ll.len+tt.len) k G)
    (live : Finset T) (h : Alt A) (w : ∀ U, Reg A (axes ∅ U) → U = ∅) :
    ∃ S U g t,
      Transport tt ll θ x k a.rates.shape A live G (S,U) t ∧
      Arms.Query.Selected A live G S U g ∧
      t ≤ 1000*(d.capacity+1)^2 + executionFee d x C k L (2*g+(U.card+U.card)) := by
  let o := (makeBoard tt ll b.limit).value
  have y : Room d o.num k G := b
  obtain ⟨F,H,g,t,e,q,z⟩ := execute_spec a u (y.valid live h w)
  obtain ⟨S,U,rfl,rfl,v⟩ := o.decode_response q
  let F := o.terms S ∪ o.pairs U
  have e₀ : Transport tt ll θ x k a.rates.shape A live G (o.unload tt ll F).value
      (transportTime tt ll b.limit o A live F t) :=
    .run rfl (o.load_spec A live).1 e
  rw [(o.unload_spec ..).1] at e₀
  have j := o.decoded S U
  unfold F at e₀
  rw [j.1,j.2] at e₀
  refine ⟨S,U,g,_,e₀,v,?_⟩
  rw [q.count,o.pair_card] at z
  exact (transport_price b.limit o A live _).trans (Nat.add_le_add_left z _)

end Boarding

end
end FastLDMI.Blocking.Tree
