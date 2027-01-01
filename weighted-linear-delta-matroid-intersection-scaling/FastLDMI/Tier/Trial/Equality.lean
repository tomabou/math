import FastLDMI.Tier.Trial.Action

/-! # Agreement on the axes already involved in the test -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}


theorem EqualOn.adjoin (a : EqualOn (active C E) R S)
    (v : Alt R) (d : Alt S) (j : FreeAt R u) (k : FreeAt S u) :
    EqualOn (active C (insert u E)) R S := by
  have h (i : Fin m ⊕ Fin n) (p : active C (insert u E) i) (g : i ≠ inr u) :
      active C E i := by
    cases i with
    | inl i => exact p
    | inr i => exact (mem_insert.mp p).resolve_left fun e => g (by rw [e])
  intro i l p q
  by_cases b : i = inr u
  · subst i; rw [j,k]
  by_cases w : l = inr u
  · subst l; rw [v.skew,d.skew,j,k]
  exact a _ _ (h _ p b) (h _ q w)

omit [Field K] in
theorem EqualOn.aux (a : EqualOn (active C E) R S) (g : T ⊆ E) :
    EqualOn (active C T) R S := by
  apply a.weaken
  rintro (i|i) h
  · exact h
  exact g h

theorem bothFree (u w : Fin n) (E : Finset (Fin n)) :
    w ∈ insert u (insert w E) ∧ u ∈ insert u (insert w E) := by simp

theorem inside (a : Good s) (h : Local C s e)
    (r : Axis V) (y : EqualOn (active C E) (Pending.decode G) (Pending.decode G'))
    (p : Alt (Pending.decode G)) (q : Alt (Pending.decode G'))
    (i : FreeAt (Pending.decode G) w) (j : FreeAt (Pending.decode G) u)
    (b : FreeAt (Pending.decode G') w) (c : FreeAt (Pending.decode G') u) :
    EqualOn (active C (insert u (insert w E)))
      (Pending.decode (applyList G (tick r e s w u)))
      (Pending.decode (applyList G' (tick r e s w u))) := by
  rw [tick_eq r e a,tick_eq r e a]
  have k := bothFree u w E
  exact (h.action k.1 k.2).inside ((y.adjoin p q i b).adjoin p q j c)

theorem outside (a : Good s) (h : Local D s e) (q : Separate C D)
    (r : Axis V) (y : EqualOn (active C E) (Pending.decode G) R)
    (i : w ∉ E) (j : u ∉ E) :
    EqualOn (active C E) (Pending.decode (applyList G (tick r e s w u))) R := by
  rw [tick_eq r e a]
  have k := bothFree u w ∅
  exact (h.action k.1 k.2).away (separated q (by simp [i,j])) y

def FreeOff (C : Fin m → Prop) (G : Sq K (m+n)) :=
  Hollow (active C univ) (Pending.decode G)

theorem FreeOff.preserve (a : Good s) (h : Local C s e)
    (r : Axis V) (w u : Fin n) (p : FreeOff C G) :
    FreeOff C (applyList G (tick r e s w u)) := by
  unfold FreeOff
  rw [tick_eq r e a]
  exact (h.action (mem_univ _) (mem_univ _)).hollow p

omit [Fintype V] [DecidableEq V] [Field K] in
theorem active_subset (s : Traverse.Entry V K) (w u : Fin n) (E : Finset (Fin n)) :
    activate s w u E ⊆ insert u (insert w E) := by
  unfold activate
  split
  · exact (subset_insert _ _).trans (subset_insert _ _)
  exact Subset.rfl

structure Shadow (C : Fin m → Prop) (E : Finset (Fin n)) (G G' : Sq K (m+n))
    (A : Polar.Change (Fin m) K) : Prop where
  pull : Pull (Pending.decode G') E A
  free : FreeOff C G'
  same : EqualOn (active C E) (Pending.decode G) (Pending.decode G')

variable {A : Polar.Change (Fin m) K}

theorem Shadow.step (g : Shadow C E G G' A) (a : Good s) (h : Local C s e)
    (r : Axis V) (p : Alt G) (i : FreeAt (Pending.decode G) w)
    (j : FreeAt (Pending.decode G) u)
    (b : FreeAt (Pending.decode G') w) (c : FreeAt (Pending.decode G') u)
    (h₁ : w ∉ E) (h₂ : u ∉ insert w E) :
    Shadow C (activate s w u E)
      (applyList G (tick r e s w u)) (applyList G' (tick r e s w u)) (A * motion e s) :=
  ⟨(tick_pull r e a g.pull h₁ h₂ c).1,g.free.preserve a h r w u,
    (inside a h r g.same (Pending.decode_alt p) g.pull.alt i j b c).aux (active_subset ..)⟩

theorem Shadow.skip (g : Shadow C E G G' A) (a : Good s) (h : Local D s e)
    (q : Separate C D) (r : Axis V) (i : w ∉ E) (j : u ∉ E) :
    Shadow C E (applyList G (tick r e s w u)) G' A :=
  ⟨g.pull,g.free,outside a h q r g.same i j⟩

end
end FastLDMI.Tier.Trial
