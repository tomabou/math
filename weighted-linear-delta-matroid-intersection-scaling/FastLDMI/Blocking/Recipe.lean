import FastLDMI.Blocking.Last

/-! Explicit semantics of a choice of one exit per consumed stage. -/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U]
    {l : Ladder C U} {c b : C} {i k j : ℕ} {x y u : U} {P T Q : Finset U}
    {R : Records U K} {rows : U → Word V K} {r : C → ℕ} {f : C → ℕ → U}

structure Allow (l : Ladder C U) (T : Finset U) (r : C → ℕ) : Prop where
  bound : ∀ ⦃c⦄, c ∈ l.blocks → r c ≤ l.depth c
  start : ∀ ⦃c⦄, c ∈ l.blocks → 0 < r c → ∀ ⦃x⦄, l.inherited c = some x → x ∈ T

def Pick (l : Ladder C U) (c : C) (k : ℕ) (x : U) :=
  x ∈ l.q.Y ∧ l.q.head x = l.atStep c k

def NoGaps (l : Ladder C U) := ∀ ⦃c k⦄, l.Stage c k → ∃ x, l.Pick c k x

def Seeded (l : Ladder C U) (r : C → ℕ) (f : C → ℕ → U) :=
  ∀ ⦃c k⦄, c ∈ l.blocks → k < r c → l.Pick c k (f c k)

def chooses (l : Ladder C U) (r : C → ℕ) (f : C → ℕ → U) (x : U) :=
  ∃ c ∈ l.blocks, ∃ k < r c, l.atStep c k = x ∨ f c k = x

noncomputable def selected (l : Ladder C U) (r : C → ℕ) (f : C → ℕ → U) :=
  by classical exact l.q.base.filter (l.chooses r f)

noncomputable def make (l : Ladder C U) (m : U → U) (r : C → ℕ) (f : C → ℕ → U) :=
  l.selected r f ∪ (l.selected r f).image m

omit [DecidableEq U] in
theorem Allow.stage (a : l.Allow T r) (m : c ∈ l.blocks) (h : k < r c) :
    l.Stage c k := ⟨m,h.trans_le (a.bound m)⟩

theorem Wiring.selected_mem (w : l.Wiring R rows) (a : l.Allow T r) (z : l.Seeded r f) :
    x ∈ l.selected r f ↔ l.chooses r f x := by
  classical
  rw [selected,mem_filter]
  exact and_iff_right_of_imp (by
    rintro ⟨c,hc,k,hk,e⟩
    rcases e with rfl|rfl
    · exact Selector.left (w.whereX (a.stage hc hk))
    exact Selector.right (z hc hk).1)

theorem Wiring.make_mem (w : l.Wiring R rows) (a : l.Allow T r)
    (z : l.Seeded r f) (h : x ∈ l.q.base) :
    x ∈ l.make R.m r f ↔ l.chooses r f x := by
  classical
  rw [make,mem_union,w.selected_mem a z]
  apply or_iff_left
  intro e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp e
  exact w.privateSlot ((filter_subset ..) hi) h

theorem Wiring.make_ok (w : l.Wiring R rows) (r : C → ℕ) (f : C → ℕ → U) :
    Paired R.m (l.make R.m r f) ∧ l.make R.m r f ⊆ R.E := by
  have sub : l.selected r f ⊆ l.q.base := by classical exact filter_subset ..
  have p : l.make R.m r f ⊆ R.E := by
    intro x h
    rcases mem_union.mp h with a|a
    · exact w.toMap.sub (sub a)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    exact R.paired.mem (w.toMap.sub (sub hi))
  refine ⟨R.paired.restrict p ?_,p⟩
  intro x h
  rcases mem_union.mp h with a|a
  · exact mem_union_right _ (mem_image_of_mem _ a)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp a
  rw [w.toMap.invol (sub hi)]
  exact mem_union_left _ hi

theorem Wiring.make_entry (w : l.Wiring R rows) (a : l.Allow T r) (z : l.Seeded r f)
    (s : l.Stage c k) :
    l.atStep c k ∈ l.make R.m r f ↔ k < r c := by
  rw [w.make_mem a z (Selector.left (w.whereX s))]
  constructor
  · rintro ⟨b,hb,j,hj,e⟩
    rcases e with e|e
    · obtain ⟨rfl,rfl⟩ := w.apartX (a.stage hb hj) s e
      exact hj
    exact False.elim (disjoint_left.mp w.disjoint (w.whereX s) (e ▸ (z hb hj).1))
  exact fun h => ⟨_,s.1,_,h,.inl rfl⟩

theorem Wiring.make_exit (w : l.Wiring R rows) (a : l.Allow T r)
    (z : l.Seeded r f) (h : y ∈ l.q.Y) :
    y ∈ l.make R.m r f ↔ ∃ c ∈ l.blocks, ∃ k < r c, f c k = y := by
  rw [w.make_mem a z (Selector.right h)]
  constructor
  · rintro ⟨c,hc,k,hk,e⟩
    rcases e with rfl|e
    · exact False.elim (disjoint_left.mp w.disjoint (w.whereX (a.stage hc hk)) h)
    exact ⟨c,hc,k,hk,e⟩
  exact fun ⟨c,hc,k,hk,e⟩ => ⟨c,hc,k,hk,.inr e⟩

theorem Wiring.make_closed (w : l.Wiring R rows) (a : l.Allow T r) (z : l.Seeded r f) :
    l.Closed (l.make R.m r f) where
  selected := by
    constructor
    · intro y h
      obtain ⟨u,m⟩ := mem_inter.mp h
      obtain ⟨c,hc,k,hk,rfl⟩ := (w.make_exit a z m).mp u
      exact mem_inter.mpr ⟨by rw [(z hc hk).2]; exact (w.make_entry a z (a.stage hc hk)).mpr hk,
        w.inX m⟩
    · intro x y hx hy e
      obtain ⟨u,m⟩ := mem_inter.mp hx
      obtain ⟨v,n⟩ := mem_inter.mp hy
      obtain ⟨c,hc,k,hk,rfl⟩ := (w.make_exit a z m).mp u
      obtain ⟨b,hb,j,hj,rfl⟩ := (w.make_exit a z n).mp v
      rw [(z hc hk).2,(z hb hj).2] at e
      obtain ⟨rfl,rfl⟩ := w.apartX (a.stage hc hk) (a.stage hb hj) e
      rfl
    intro x h
    obtain ⟨u,m⟩ := mem_inter.mp h
    obtain ⟨c,k,s,rfl⟩ := w.allX _ m
    have h := (w.make_entry a z s).mp u
    have b := z s.1 h
    exact ⟨_,mem_inter.mpr ⟨(w.make_exit a z b.1).mpr ⟨c,s.1,k,h,rfl⟩,b.1⟩,b.2⟩
  step c k s e := (w.make_entry a z (s.early (Nat.le_succ _))).mpr
    ((Nat.lt_succ_self _).trans ((w.make_entry a z s).mp e))

theorem Wiring.make_span (w : l.Wiring R rows) (a : l.Allow T r) (z : l.Seeded r f)
    (bc : c ∈ l.blocks) : l.span (l.make R.m r f) c = r c := by
  have d := w.make_closed a z
  apply le_antisymm
  · by_contra! e
    obtain ⟨s,m⟩ := d.prepared bc e
    exact lt_irrefl _ ((w.make_entry a z s).mp m)
  by_contra! e
  have s := a.stage bc e
  exact lt_irrefl _ ((d.atStep s).mp ((w.make_entry a z s).mpr e))

theorem Wiring.make_active (w : l.Wiring R rows) (a : l.Allow T r) (z : l.Seeded r f) :
    l.Active T (l.make R.m r f) :=
  ⟨w.make_closed a z,fun _ m e => a.start m (by rwa [w.make_span a z m] at e)⟩

theorem Wiring.make_last (w : l.Wiring R rows) (a : l.Allow T r) (z : l.Seeded r f)
    (bc : c ∈ l.blocks) (h : k+1 = r c) : l.Last (l.make R.m r f) c (f c k) := by
  have u : k < r c := by omega
  have y := z bc u
  exact ⟨k,⟨a.stage bc u,(w.make_exit a z y.1).mpr ⟨c,bc,k,u,rfl⟩,y.1,y.2⟩,
    h.trans (w.make_span a z bc).symm⟩

end FastLDMI.Blocking.Ladder
