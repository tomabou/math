import FastLDMI.Execution.Packet
import FastLDMI.Execution.Install

/-! # Using the simulated calls at procedure boundaries

The biconditionals here keep the observed times fixed. In particular a
caller cannot choose a smaller bill by changing the order in which it
represents a path. The isomorphism acts on a ticket's pointer, with
neither table movements nor backwards searches at call boundaries. -/

namespace FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Arms Arms.Dag Finset Control Numeric Numeric.Power
open MM (Result)
open MM.Schur (Sq)
noncomputable section

variable {K : Type} {N k b t m quota acc : ℕ} {X : Group N K}
  {ll rr : List (Group N K)} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S P : Finset (Fin N)} {u v i j : Fin N}
  {s : Stack N K} {f : Forecast N K}

variable [Field K] [DecidableEq K] {d : Curve.Sizes}

/-- A leaf of a valid installed group reads two rows and saves the tail
pointer. The proof of the size check connects it to the two-cell read. -/
theorem leaf (x : Header N K) (a : x.Valid axis) (w : x.view.Suits g B k)
    (l : proceed quota acc x.view.size) (h : x.view.size ≤ 2)
    (e : readPair x.data.rows = some (u,v)) {z : Physical N K}
    (p : Walk axis g B k quota (acc+2) ⟨ll,b+2,z⟩ f t) :
    Walk axis g B k quota acc ⟨x.view::ll,b,z⟩ (f.post x.view ⟨ll,u,v,b⟩) (askWork+t) :=
  .leaf l h ((pair_spec x a w h).mp e) p

theorem start_period (a : Axis (Index d)) (g₀ : Index d → Index d)
    (y : Chest d K) (q : Forecast d.capacity K) (r : Sheet d.capacity)
    (z : PacketInput d K) (n : ℕ) :
    Project a g₀ y.scratch k quota 0 y.stack q t ∧ Tree.prepare y q = ⟨(r,z),n⟩ ↔
    Walk a g₀ (chest y).scratch k quota 0 (chest y).stack (forecast q) t ∧
      activate (chest y) (forecast q) = ⟨(r,payload z),n⟩ := by
  rw [walk_exact,activate_exact]
  have inj : Function.Injective (payload (d:=d) (K:=K)) :=
    Function.LeftInverse.injective payload_payload
  obtain ⟨⟨r',z'⟩,n'⟩ := Tree.prepare y q
  simp only [chest,Result.mk.injEq,Prod.mk.injEq,inj.eq_iff]

theorem winner (q : Authority N K) (r : Extract N K)
    (a : q.tag.left = u) (b : q.tag.right = v) :
    Recover q.tag.path P u v i j r t ↔
      Restore (ticket q).tag.path P u v i j (receipt r) t := by
  rw [← a,← b]
  exact restore_trial q

end
end FastLDMI.Blocking.Tree.Front
