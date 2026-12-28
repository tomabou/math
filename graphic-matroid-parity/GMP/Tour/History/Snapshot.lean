import GMP.Tour.History.Interface

/-!
# Semantics of the dynamic history

A snapshot retains one common rotation and the exact rank functions at
all earlier dates. Only the current basis is needed to justify a change.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

variable {n m Q bits t i j x : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {rows : Array Tree.Row} {d : Data} {r : Times} {onTree : ℕ → Bool} {rot : ℕ → ℕ}

structure Snapshot (G : Instance (Fin n) (Fin m)) (Q bits t : ℕ)
    (rot : ℕ → ℕ) (onTree : ℕ → Bool) (r : Times) (d : Data) : Prop where
  header : d.1.2 = (n+1,room n m,bits,t)
  base : rankAt d.1.1 = r 0
  small : room n m ≤ 2^bits
  ready : Ready (room n m) Q bits r t d.2
  now : Realizes G onTree rot (r t)

theorem init_spec (chart : Tree.Chart G s rows) (small : room n m ≤ 2^bits) (Q : ℕ) :
    let z := init (GMP.encode G) rows bits
    (∃ rot r, Snapshot G Q bits 0 rot (chartOn rows) r z.1) ∧
      z.2 ≤ 108+174*n+232*m := by
  obtain ⟨sz,⟨rot,h⟩,cost⟩ := setup_spec chart
  let p := (setup (GMP.encode G) rows).1
  let r := fun _ : ℕ => rankAt p
  have ready : Ready (room n m) Q bits r 0 #[] :=
    ⟨Valid.empty _ _ _ _,Nat.zero_le _,by simp,fun _ _ _ hx => h.ordered.bound hx⟩
  refine ⟨⟨rot,r,?_,rfl,small,ready,h⟩,?_⟩
  · change (n+1,p.size,bits,0) = _
    exact congrArg (fun k => (n+1,k,bits,0)) sz
  simp only [init,Cost.bind,make,keep,Cost.add,size,newArray]
  omega

namespace Snapshot

theorem lookup_spec (h : Snapshot G Q bits t rot onTree r d) (hi : i ≤ t) :
    ReadsRank (room n m) (travelCost bits+3) (lookup d i) (r i) := by
  have work (x : ℕ) (hx : x < room n m) :
      (lookup d i x).1 = r i x ∧ (lookup d i x).2 ≤ travelCost bits+3 := by
    have first : fetch d.1.1 x = (r 0 x,2) := by rw [← h.base]; rfl
    obtain ⟨eq,c⟩ := h.ready.travel_forward hi hx
    simp only [lookup,Cost.bind,h.header,first]
    exact ⟨eq,by omega⟩
  exact ⟨fun x hx => (work x hx).1,fun x hx => (work x hx).2⟩

theorem current_spec (h : Snapshot G Q bits t rot onTree r d) :
    ReadsRank (room n m) (travelCost bits+3) (current d) (r t) := by
  rw [current,h.header]
  exact h.lookup_spec le_rfl

theorem between_spec (h : Snapshot G Q bits t rot onTree r d) (hi : i ≤ t) (hj : j ≤ t)
    (hx : x < room n m) :
    let z := between d.2 bits i j (r i x)
    z.1 = r j x ∧ z.2 ≤ 2*travelCost bits+1 := by
  obtain ⟨back,c⟩ := h.ready.travel_backward hi hx
  obtain ⟨front,k⟩ := h.ready.travel_forward hj hx
  simp only [between,Cost.bind,back]
  exact ⟨front,by omega⟩

end Snapshot
end GMP.Tour.History
