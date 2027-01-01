import FastLDMI.Blocking.Recipe

/-! Realise any permitted final exits, extending a previously selected
prefix as a set of actual positions. Only the final exit is constrained
at a changed block. -/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U]
    {l : Ladder C U} {c : C} {k : ℕ} {x : U} {P T : Finset U}
    {R : Records U K} {rows : U → Word V K} {r : C → ℕ} {f : C → ℕ → U}

theorem empty_closed (l : Ladder C U) : l.Closed ∅ := by
  constructor
  · constructor <;> simp
  simp

@[simp] theorem empty_span (l : Ladder C U) (c : C) : l.span ∅ c = 0 := by simp [span]

theorem Wiring.contains (w : l.Wiring R rows) (a : l.Allow T r) (z : l.Seeded r f)
    (d : l.Closed P) (p : Paired R.m P) (sub : P ⊆ R.E)
    (mono : ∀ c ∈ l.blocks, l.span P c ≤ r c)
    (copy : ∀ c ∈ l.blocks, ∀ k < l.span P c, f c k ∈ P) :
    P ⊆ l.make R.m r f := by
  have b : P ∩ l.q.base ⊆ l.make R.m r f := by
    intro x m
    obtain ⟨u,v⟩ := mem_inter.mp m
    rcases mem_union.mp v with i|i
    · obtain ⟨c,k,s,rfl⟩ := w.allX _ i
      exact (w.make_entry a z s).mpr (((d.atStep s).mp u).trans_le (mono _ s.1))
    obtain ⟨c,k,s,e⟩ := w.allX _ (w.inX i)
    have g : l.Exit P c k x := ⟨s,u,i,e.symm⟩
    have h := g.early d
    have j := h.trans_le (mono _ s.1)
    have y := z s.1 j
    exact (w.make_exit a z i).mpr ⟨c,s.1,k,j,
      d.selected.inj (copy _ s.1 _ h) y.1 u i (y.2.trans e)⟩
  intro x h
  rw [w.toMap.split p sub] at h
  rcases mem_union.mp h with v|v
  · exact b v
  obtain ⟨y,m,rfl⟩ := mem_image.mp v
  exact (w.make_ok r f).1.mem (b m)

theorem Wiring.extend (w : l.Wiring R rows) (a : l.Allow T r) (g : l.NoGaps)
    (d : l.Closed P) (p : Paired R.m P) (sub : P ⊆ R.E)
    (mono : ∀ c ∈ l.blocks, l.span P c ≤ r c)
    {goal : C → U → Prop}
    (hit : ∀ c ∈ l.blocks, l.span P c < r c →
      ∀ k, k+1 = r c → ∃ y, l.Pick c k y ∧ goal c y) :
    ∃ Q, P ⊆ Q ∧ Paired R.m Q ∧ Q ⊆ R.E ∧ l.Active T Q ∧
      (∀ c ∈ l.blocks, l.span Q c = r c) ∧
      (∀ c ∈ l.blocks, l.span P c < r c → ∃ y, l.Last Q c y ∧ goal c y) := by
  classical
  have fexists (c : C) (k : ℕ) : ∃ y, c ∈ l.blocks → k < r c →
      l.Pick c k y ∧ (k < l.span P c → y ∈ P) ∧
      (l.span P c < r c → k+1 = r c → goal c y) := by
    by_cases u : c ∈ l.blocks
    · by_cases t : k < r c
      · by_cases e : k < l.span P c
        · obtain ⟨y,f⟩ := d.exit w u e
          exact ⟨y,fun _ _ => ⟨⟨f.pos,f.eq⟩,fun _ => f.mem,fun _ _ => by omega⟩⟩
        by_cases j : k+1 = r c
        · obtain ⟨y,m,z⟩ := hit c u (by omega) k j
          exact ⟨y,fun _ _ => ⟨m,fun _ => by omega,fun _ _ => z⟩⟩
        obtain ⟨y,m⟩ := g (a.stage u t)
        exact ⟨y,fun _ _ => ⟨m,fun _ => by omega,fun _ _ => by omega⟩⟩
      exact ⟨l.atStep c k,fun _ h => (t h).elim⟩
    exact ⟨l.atStep c k,fun h => (u h).elim⟩
  choose f h using fexists
  have z : l.Seeded r f := fun c k u t => (h c k u t).1
  have m : P ⊆ l.make R.m r f := w.contains a z d p sub mono
    (fun c u k e => (h c k u (e.trans_le (mono c u))).2.1 e)
  obtain ⟨paired,made⟩ := w.make_ok r f
  refine ⟨_,m,paired,made,w.make_active a z,fun _ => w.make_span a z,?_⟩
  intro c u t
  let k := r c - 1
  have e : k+1 = r c := by unfold k; omega
  exact ⟨_,w.make_last a z u e,(h c k u (by omega)).2.2 t e⟩

theorem Wiring.begin (w : l.Wiring R rows) (a : l.Allow T r) (g : l.NoGaps)
    {goal : C → U → Prop}
    (hit : ∀ c ∈ l.blocks, 0 < r c →
      ∀ k, k+1 = r c → ∃ y, l.Pick c k y ∧ goal c y) :
    ∃ Q, Paired R.m Q ∧ Q ⊆ R.E ∧ l.Active T Q ∧
      (∀ c ∈ l.blocks, l.span Q c = r c) ∧
      (∀ c ∈ l.blocks, 0 < r c → ∃ y, l.Last Q c y ∧ goal c y) := by
  obtain ⟨Q,_,p,u,m,n,e⟩ := w.extend a g (empty_closed l) (Paired.empty _)
    (empty_subset _) (by simp) (goal := goal) (by simpa using hit)
  exact ⟨Q,p,u,m,n,by simpa using e⟩

end FastLDMI.Blocking.Ladder
