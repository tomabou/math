import FastLDMI.Blocking.Signal

/-!
A simultaneous substitution principle. Each changed coordinate can
be tested with the others held fixed. This preserves unchanged final
exits exactly and permits arbitrary legal intermediate exits.
-/

namespace FastLDMI.Blocking
open LDMI Finset Layers

variable {U V K : Type} [Field K] [DecidableEq V] [Fintype V]
    {S D : Finset V} {u : V → V → K} {B : Mat V K} {z : Option (V → K)}

theorem Dressed.switch (h : Dressed B u S z) (a : Alt B) (sub : D ⊆ S)
    {good : V → (V → K) → Prop}
    (supply : ∀ i ∈ D, ∀ q, test q (u i) ≠ 0 → ∃ v, good i v ∧ test q v ≠ 0) :
    ∃ v, Dressed B v S z ∧ (∀ i ∈ D, good i (v i)) ∧ ∀ i ∉ D, v i = u i := by
  induction D using Finset.induction_on with
  | empty => exact ⟨u,h,by simp,by simp⟩
  | @insert i D hi ih =>
    have d : D ⊆ insert i D := subset_insert _ _
    obtain ⟨v,r,k,m⟩ := ih (d.trans sub) (fun j hj => supply j (d hj))
    obtain ⟨q,b,e⟩ := r.request a (sub (mem_insert_self ..))
    rw [m i hi] at b
    obtain ⟨w,p,t⟩ := supply i (mem_insert_self ..) q b
    refine ⟨_,e w t,?_,?_⟩
    · intro j hj
      by_cases u : j = i
      · subst j; simpa using p
      rw [Function.update_of_ne u]
      exact k _ ((mem_insert.mp hj).resolve_left u)
    intro j hj
    simp only [mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1,m j hj.2]

namespace Ladder

variable [DecidableEq U] {l : Ladder V U} {p : Places U V} {T P : Finset U}
    {R : Records U K} {rows : U → Word V K} {r : V → ℕ}

def Offer (l : Ladder V U) (rows : U → Word V K) (r : V → ℕ) (c : V) (v : V → K) :=
  ∀ k, k+1 = r c → ∃ y, l.Pick c k y ∧ values rows y = v

def Available (l : Ladder V U) (rows : U → Word V K) (r : V → ℕ) (c : V) (v : V → K) :=
  ∀ q, test q v ≠ 0 → ∀ k, k+1 = r c → ∃ y, l.Pick c k y ∧ test q (values rows y) ≠ 0

def revise (l : Ladder V U) (P : Finset U) (r : V → ℕ) :=
  l.blocks.filter (fun c => l.span P c < r c)

omit [DecidableEq V] [Fintype V] in
theorem revise_lit (l : Ladder V U) (P : Finset U) (r : V → ℕ) : l.revise P r ⊆ l.lit r := by
  intro c hc
  obtain ⟨m,t⟩ := mem_filter.mp hc
  exact lit_mem.mpr ⟨m,by omega⟩

theorem Signal.choose (h : l.Signal p T B r z u) (a : Alt B)
    (hit : ∀ c ∈ l.blocks, l.span P c < r c → l.Available rows r c (u c)) :
    ∃ v, l.Signal p T B r z v ∧
      (∀ c ∈ l.blocks, l.span P c < r c → l.Offer rows r c (v c)) ∧
      ∀ c ∈ l.blocks, l.span P c = r c → v c = u c := by
  have sub : l.revise P r ⊆ l.area p T r := (l.revise_lit P r).trans subset_union_right
  have supply : ∀ c ∈ l.revise P r, ∀ q, test q (u c) ≠ 0 →
      ∃ v, l.Offer rows r c v ∧ test q v ≠ 0 := by
    intro c hc q t
    obtain ⟨m,e⟩ := mem_filter.mp hc
    have k : (r c-1)+1 = r c := by omega
    obtain ⟨y,f,g⟩ := hit _ m e q t _ k
    refine ⟨_,?_,g⟩
    intro j hj
    have u : j = r c-1 := by omega
    subst j
    exact ⟨_,f,rfl⟩
  obtain ⟨v,f,m,w⟩ := h.works.switch a sub supply
  refine ⟨v,⟨fun i hi => (w i (fun e => hi (l.revise_lit P r e))).trans (h.outside i hi),f⟩,
    fun i u t => m _ (mem_filter.mpr ⟨u,t⟩),fun i _ e => w _ ?_⟩
  exact fun h => (mem_filter.mp h).2.ne e

variable [Fintype U]

theorem Wiring.route (w : l.Wiring R rows) (n : l.Names p) (v : l.Values rows p)
    (t : T ⊆ l.sources) (b : Alt B) (ph : l.Physical R rows B) (ng : l.NoGaps)
    (paired : Paired R.m P) (sub : P ⊆ R.E) (d : l.Closed P)
    (move : l.Allow T r) (h : l.Signal p T B r z u)
    (mono : ∀ c ∈ l.blocks, l.span P c ≤ r c)
    (same : ∀ c ∈ l.blocks, l.span P c = r c → ∀ y, l.Last P c y → Ray (values rows y) (u c))
    (hit : ∀ c ∈ l.blocks, l.span P c < r c → l.Available rows r c (u c)) :
    ∃ Q, P ⊆ Q ∧ Paired R.m Q ∧ Q ⊆ R.E ∧ l.Active T Q ∧
      (∀ c ∈ l.blocks, l.span Q c = r c) ∧ Observes R.A (values rows) (T ∪ Q) z := by
  obtain ⟨y,c,offers,eq⟩ := h.choose b hit
  obtain ⟨Q,m,q,mq,s,f,g⟩ := w.extend move ng d paired sub mono
    (goal := fun i x => values rows x = y i) offers
  have agrees : l.Matches Q rows y := by
    intro i x a
    obtain ⟨hi,le⟩ := a.block
    rcases (mono i hi).eq_or_lt with e|j
    · rw [eq i hi e]
      have k := f i hi
      obtain ⟨u,z⟩ := d.last w hi (by omega)
      rw [a.unique s.toClosed (z.later m (e.trans k.symm))]
      exact same i hi e _ z
    obtain ⟨u,g,h⟩ := g i hi j
    rw [a.unique s.toClosed g,h]
  obtain ⟨e1,e2⟩ := fixed_eq l p T f
  have fix : l.Fixed (l.span Q) y := by rw [Fixed,e1]; exact c.outside
  refine ⟨Q,m,q,mq,s,f,(s.iff_dressed w n v t q mq b ph fix agrees).mpr ?_⟩
  rw [e2]
  exact c.works

theorem Wiring.start (w : l.Wiring R rows) (n : l.Names p) (v : l.Values rows p)
    (t : T ⊆ l.sources) (b : Alt B) (ph : l.Physical R rows B) (ng : l.NoGaps)
    (move : l.Allow T r) (h : l.Signal p T B r z u)
    (hit : ∀ c ∈ l.blocks, 0 < r c → l.Available rows r c (u c)) :
    ∃ Q, Paired R.m Q ∧ Q ⊆ R.E ∧ l.Active T Q ∧
      (∀ c ∈ l.blocks, l.span Q c = r c) ∧ Observes R.A (values rows) (T ∪ Q) z := by
  obtain ⟨Q,_,q,m,a,f,s⟩ := w.route n v t b ph ng (Paired.empty _) (empty_subset _)
    (empty_closed l) move h (by simp) (by
      intro c _ _ y i; exact False.elim (notMem_empty _ i.mem)) (by simpa using hit)
  exact ⟨Q,q,m,a,f,s⟩

end Ladder
end FastLDMI.Blocking
