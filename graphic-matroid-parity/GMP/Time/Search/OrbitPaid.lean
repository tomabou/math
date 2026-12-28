import GMP.Time.Search.OrbitAdvance

/-!
# Funding insertions, unions, and activation in batches
-/

namespace GMP.Search.Orbit

open Mini

open Mini.Local

variable {b c : System} {p q : Line} {R I S : Rel} {i j t : ℕ}

namespace Paid

theorem initial (g : Good b) : Paid b Eq (fun _ _ => False) := by
  classical
  let age (x : ℕ) := if liveSlot b x then 0 else 1
  let p : Line :=
    ⟨0,fun _ => Eq,age,fun _ _ h => h,fun _ _ => eq_equivalence,
      fun _ q => (Nat.not_lt_zero _ q).elim,fun _ _ _ _ h n => (n h).elim,
      fun i => by unfold age; split <;> omega⟩
  refine ⟨p,g,rfl,?_,?_,fun _ _ h => h.elim⟩
  · intro x
    change age x ≤ 0 ↔ liveSlot b x
    by_cases e : liveSlot b x <;> simp [age,e]
  intro x y hx hy h
  change age x < age y at h
  have u : liveSlot b x := .inr hx
  have v : liveSlot b y := .inr hy
  simp [age,u,v] at h

theorem bound (a : Paid b R I) :
    tally b.k I ≤ 3 * (b.k * (Nat.log 2 b.k + 1)) := by
  obtain ⟨_,v⟩ := a
  exact v.bound

theorem advance (a : Paid b R I) (v : Advance b c) (g : Good c) : Paid c R I := by
  obtain ⟨p,z⟩ := a
  have h : Line.jump (p.atTime p.last) R := .inl z.current.symm
  obtain ⟨q,d⟩ := Line.tick (p:=p) (A:=liveSlot c) h z.equiv
    (fun _ _ w n => v.live _ (z.active w n)) (fun i x => v.live _ ((z.awake i).mp x))
  exact ⟨q,z.next v d g⟩

theorem merge (a : Paid b R I) (x : liveSlot b i) (y : liveSlot b j) :
    Paid b (joinR R i j) I := by
  obtain ⟨p,z⟩ := a
  have h : Line.jump (p.atTime p.last) (joinR R i j) :=
    .inr ⟨i,j,by rw [z.current]⟩
  have alive : ∀ u v, joinR R i j u v → u ≠ v → liveSlot b u := by
    rintro u v (s|⟨s,_⟩|⟨s,_⟩) n
    · exact z.active s n
    · exact if e : u = i then e.symm ▸ x else z.active s e
    exact if e : u = j then e.symm ▸ y else z.active s e
  obtain ⟨q,d⟩ := Line.tick (p:=p) h (joinR.equiv z.equiv i j) alive
    (fun i x => (z.awake i).mp x)
  exact ⟨q,z.next (.same b) d z.good⟩

end Paid

end GMP.Search.Orbit

