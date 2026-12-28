import GMP.Near.Typed.Build

/-!
# Simulating a logical transition by a bounded binary path

Every actual edge either advances one slot or dispatches a certified
neighbor and resets the slot index. No path can enter a small list.
-/

namespace GMP.Near.Typed

open GMP.Cluster GMP.Near.Route

variable {x : Frame} {u v : Vertex} {f : Bool} {R K i j t : ℕ} {g : Graph}

theorem Model.edge (h : Model f x g) (fit : Fits x u) (lt : j < 128)
    (a : arc g (position x.D u j) i) :
    u.2.1 < 32 ∧
      ((j < 127 ∧ i = position x.D u (j+1)) ∨ ∃ v, dispatch x f u v ∧ i = root x v) := by
  obtain ⟨ne,left⟩ := a
  rw [h.pair_eq fit lt,pair] at left
  by_cases large : 32 ≤ u.2.1
  · rw [ite_eq_left large] at left
    exact (ne (left.elim id id)).elim
  rw [ite_eq_right large] at left
  refine ⟨lt_of_not_ge large,?_⟩
  rcases left with first|second
  · change i = (if j < 127 then position x.D u (j+1) else 0) at first
    split at first
    next ok => exact .inl ⟨ok,first⟩
    exact (ne first).elim
  change i = (if (transit ((f,x),u,j)).2 then root x (transit ((f,x),u,j)).1 else 0) at second
  split at second
  next ok => exact .inr ⟨_,transit_iff.mp ok,second⟩
  exact (ne second).elim

theorem Model.chain (h : Model f x g) (fit : Fits x u) (ord : u.2.1 < 32) (lt : j < 128) :
    reaches g (root x u) (position x.D u j) := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    apply Relation.ReflTransGen.tail (ih (Nat.lt_of_succ_lt lt))
    refine ⟨Nat.ne_of_gt (fit.valid lt).1,.inl ?_⟩
    rw [h.pair_eq fit (Nat.lt_of_succ_lt lt),pair,ite_eq_right ord.not_ge]
    exact (ite_eq_left (show j < 127 by omega)).symm

theorem Model.move (h : Model f x g) (ready : Route.Ready x R K)
    (edge : dispatch x f u v) : reaches g (root x u) (root x v) := by
  obtain ⟨j,lt,eq⟩ := has_channel edge
  have fit := edge.src.fit ready
  apply Relation.ReflTransGen.tail (h.chain fit edge.src.2 lt)
  refine ⟨Nat.ne_of_gt (edge.dst.fit ready).root.1,.inr ?_⟩
  rw [h.pair_eq fit lt,pair,ite_eq_right edge.src.2.not_ge]
  simp only [eq,ite_true]

theorem Model.simulate (h : Model f x g) (ready : Route.Ready x R K)
    (walk : path x f u v) : reaches g (root x u) (root x v) := by
  induction walk with
  | refl => exact .refl
  | tail _ edge ih => exact ih.trans (h.move ready edge)

theorem Model.project (h : Model f x g) (ready : Route.Ready x R K) (fit : Fits x u)
    (walk : reaches g (root x u) i) :
    ∃ v j, Fits x v ∧ j < 128 ∧ i = position x.D v j ∧ path x f u v := by
  induction walk with
  | refl => exact ⟨u,0,fit,by decide,rfl,.refl⟩
  | tail _ edge ih =>
    obtain ⟨v,j,vfit,lt,rfl,prev⟩ := ih
    rcases (h.edge vfit lt edge).2 with ⟨ok,eq⟩|⟨w,hop,eq⟩
    · exact ⟨v,j+1,vfit,by omega,eq,prev⟩
    exact ⟨w,0,hop.dst.fit ready,by decide,eq,prev.tail hop⟩

theorem Model.exact (h : Model f x g) (ready : Route.Ready x R K) (fit : Fits x u)
    (target : Fits x v) : reaches g (root x u) (root x v) ↔ path x f u v := by
  refine ⟨?_,h.simulate ready⟩
  intro walk
  obtain ⟨w,j,wfit,lt,eq,logical⟩ := h.project ready fit walk
  have read := target.decode (j := 0) (by decide)
  unfold root at eq
  rw [eq,wfit.decode lt] at read
  have same : w = v := congrArg Prod.fst read
  exact same ▸ logical

end GMP.Near.Typed
