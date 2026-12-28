import GMP.Near.Bins.Activate

/-!
# Reusing the hierarchy after deletions and mergers

Only the external payload changes. Neither layer of cursors
nor the assertion cache is rewritten by this operation.
-/

namespace GMP.Near.Bins

variable {E : Type}

def replace (v : Active E) (e : E) : Active E :=
  let b := v.2.1
  (v.1,((b.1.1,((b.1.2.1.1,e),b.1.2.2)),b.2),v.2.2)

variable {N : Network} {x : Epoch} {R : Rule x} {S T : Snapshot E} {A B : ℕ} {v : Active E}

theorem Changes.pool (h : Changes S T) (x : Epoch) :
    Prefix.Advances (Bins.pool x S) (Bins.pool x T) := by
  obtain ⟨z,c⟩ := x
  exact h.inner (fun _ i hi => ⟨i,hi,rfl⟩)

theorem Online.valid (h : Online N R S A B v) : S.valid (payload v) := by
  obtain ⟨_,_,_,_,_,ready⟩ := h
  exact ready.1.1.2.1.2.2

theorem Online.epoch (h : Online N R S A B v) : embedded v.2.1 = x := by
  obtain ⟨_,_,_,_,_,ready⟩ := h
  exact ready.1.1.2.1.1

theorem Online.replace (h : Online N R S A B v) (change : Changes S T)
    (e : E) (ok : T.valid e) : Online N R T A B (Bins.replace v e) := by
  obtain ⟨graph,d,r,f,made,ready⟩ := h
  have state := ready.1
  have next := change.pool x
  have inner : Prefix.Stored (pool x S) d v.2.1.1.2.2 := state.1.2.2
  have outer := (next.layer inner.listed).indirect (made.points S A)
  refine ⟨graph,d,r,f,made,?_,ready.2.later (change.current N R d r f A B)⟩
  exact ⟨⟨state.1.1,⟨state.1.2.1.1,state.1.2.1.2.1,ok⟩,inner.later next⟩,state.2.later outer⟩

theorem Online.change (h : Online N R S A B v) (step : Changes S T)
    (ok : T.valid (payload v)) : Online N R T A B v :=
  h.replace step _ ok

def lock (S : Snapshot E) (e : E) : Snapshot E :=
  { S with valid := fun z => S.valid z ∧ z = e }

theorem lock_in (S : Snapshot E) (e : E) : Changes S (lock S e) :=
  ⟨le_rfl,fun _ h => h,fun _ _ h => h,fun _ _ _ h => h⟩

theorem lock_out (S : Snapshot E) (e : E) : Changes (lock S e) S :=
  ⟨le_rfl,fun _ h => h,fun _ _ h => h,fun _ _ _ h => h⟩

theorem Honors.lock {a : Access E} (h : Honors x S a) (e : E) :
    Honors x (Bins.lock S e) a :=
  ⟨fun z hz => h.active z hz.1,fun z hz => h.color z hz.1,fun z hz => h.key z hz.1⟩

end GMP.Near.Bins
