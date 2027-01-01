import FastLDMI.Blocking.LadderCount

/-! In a valid prefix, each blind entrance must take the preceding exit
or the start. These edges are disjoint and can be removed simultaneously. -/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U]
    {l : Ladder C U} {c b : C} {k j : ℕ} {x y i : U} {P T S : Finset U}
    {R : Records U K} {rows : U → Word V K}

def raw (l : Ladder C U) (T P : Finset U) := T ∪ (P ∩ l.q.base)

def hook (l : Ladder C U) (x : U) :=
  ∃ c k, l.Stage c k ∧ l.Needs c k ∧ l.atStep c k = x

def taken (l : Ladder C U) (P : Finset U) (y : U) :=
  ∃ c k, c ∈ l.blocks ∧ k < l.span P c ∧ l.link c k y

noncomputable def hooks (l : Ladder C U) (P : Finset U) :=
  by classical exact P.filter l.hook

noncomputable def kept (l : Ladder C U) (T P : Finset U) :=
  by classical exact (l.raw T P).filter (fun x => ¬l.hook x ∧ ¬l.taken P x)

omit [DecidableEq U] in
@[simp] theorem hooks_mem : x ∈ l.hooks P ↔ x ∈ P ∧ l.hook x := by classical simp [hooks]

@[simp] theorem kept_mem : x ∈ l.kept T P ↔ x ∈ l.raw T P ∧ ¬l.hook x ∧ ¬l.taken P x := by
  classical simp [kept]

theorem Wiring.hookX (w : l.Wiring R rows) (e : l.hook x) : x ∈ l.q.X := by
  obtain ⟨_,_,s,_,rfl⟩ := e
  exact w.whereX s

theorem Wiring.free (w : l.Wiring R rows) (e : l.taken P y) : y ∉ l.q.X := by
  obtain ⟨c,k,u,h,e⟩ := e
  rcases w.link_vertex ⟨u,h.trans_le (span_le ..)⟩ e with a|a
  · exact w.no_X a
  exact disjoint_right.mp w.disjoint a

theorem Wiring.raw_sub (_w : l.Wiring R rows) (t : T ⊆ l.sources) :
    l.raw T P ⊆ l.sources ∪ l.q.base :=
  union_subset_union t inter_subset_right

theorem Wiring.pullback (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (m : x ∈ l.raw T P) (h : x ∈ l.q.base) : x ∈ P :=
  (mem_inter.mp ((mem_union.mp m).resolve_left (fun s => w.no_source h (t s)))).1

theorem Active.link_on (a : l.Active T P) (w : l.Wiring R rows)
    (s : l.Stage c k) (p : l.atStep c k ∈ P) (r : l.Needs c k) :
    ∃ y ∈ l.raw T P, l.link c k y := by
  cases k with
  | zero =>
    obtain ⟨y,h⟩ := Option.ne_none_iff_exists'.mp
      (r.resolve_left (not_not.mpr rfl))
    exact ⟨y,mem_union_left _ (a.start s.1 ((a.atStep s).mp p) h),h⟩
  | succ k =>
    obtain ⟨y,u,m,h⟩ := a.selected.onto (a.step s p) (w.whereX (s.early (Nat.le_succ _)))
    exact ⟨y,mem_union_right _ (mem_inter.mpr ⟨u,Selector.right m⟩),m,h⟩

theorem Active.single (a : l.Active T P) (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (m : y ∈ l.raw T P) (n : i ∈ l.raw T P) (u : l.link c k y) (v : l.link c k i) :
    y = i := by
  cases k with
  | zero => exact Option.some.inj (u.symm.trans v)
  | succ k =>
    exact a.selected.inj (w.pullback t m (Selector.right u.1)) u.1
      (w.pullback t n (Selector.right v.1)) v.1 (u.2.trans v.2.symm)

theorem Active.live (a : l.Active T P) (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (m : x ∈ l.hooks P) :
    ∃ y : U, y ∈ l.raw T P ∧ Edge R.A x y ∧
      ∀ i ∈ l.raw T P, Edge R.A x i → i = y := by
  obtain ⟨p,c,k,s,n,rfl⟩ := hooks_mem.mp m
  obtain ⟨y,u,f⟩ := a.link_on w s p n
  exact ⟨y,u,(w.contacts s n y (w.raw_sub t u)).mpr f,
    fun i h e => a.single w t h u ((w.contacts s n i (w.raw_sub t h)).mp e) f⟩

theorem Wiring.needed (_w : l.Wiring R rows) {c k} (u : l.link c k x) :
    l.Needs c k := by
  cases k with
  | zero => exact .inr (by rw [show l.inherited c = some x from u]; simp)
  | succ k => exact needs_succ ..

theorem Wiring.tether (w : l.Wiring R rows) (t : T ⊆ l.sources) (a : l.Active T P)
    (m : x ∈ l.hooks P) (u : y ∈ l.raw T P) (e : Edge R.A x y) :
    ∃ c k, c ∈ l.blocks ∧ k < l.span P c ∧ l.atStep c k = x ∧ l.link c k y := by
  obtain ⟨p,c,k,s,n,rfl⟩ := hooks_mem.mp m
  exact ⟨c,k,s.1,(a.atStep s).mp p,rfl,(w.contacts s n _ (w.raw_sub t u)).mp e⟩

variable [DecidableEq V]

theorem Active.pendant (a : l.Active T P) (w : l.Wiring R rows) (t : T ⊆ l.sources) :
    ∃ f, Pendant R.A (values rows) (l.raw T P) (l.hooks P) f := by
  classical
  have v (x : U) : ∃ y : U, x ∈ l.hooks P → y ∈ l.raw T P ∧ Edge R.A x y ∧
      ∀ i ∈ l.raw T P, Edge R.A x i → i = y := by
    by_cases p : x ∈ l.hooks P
    · obtain ⟨y,g⟩ := a.live w t p
      exact ⟨y,fun _ => g⟩
    exact ⟨x,fun m => (p m).elim⟩
  choose f h using v
  refine ⟨f,?_,fun _ m => (h _ m).1,?_,?_,fun _ m => (h _ m).2.1,?_,
    fun _ m => (h _ m).2.2⟩
  · intro x m
    obtain ⟨p,u⟩ := hooks_mem.mp m
    exact mem_union_right _ (mem_inter.mpr ⟨p,Selector.left (w.hookX u)⟩)
  · intro x m g
    obtain ⟨c,k,u,l',_,e⟩ := w.tether t a m (h _ m).1 (h _ m).2.1
    exact w.free (P := P) ⟨c,k,u,l',e⟩ (w.hookX (hooks_mem.mp g).2)
  · intro x y m g e
    obtain ⟨c,k,u,hx,rfl,lx⟩ := w.tether t a m (h _ m).1 (h _ m).2.1
    obtain ⟨b,j,q,hy,rfl,ly⟩ := w.tether t a g (h _ g).1 (h _ g).2.1
    rw [e] at lx
    obtain ⟨rfl,rfl⟩ := w.link_unique (a.prepared u hx).1 (a.prepared q hy).1 lx ly
    rfl
  intro x m
  obtain ⟨_,c,k,s,r,rfl⟩ := hooks_mem.mp m
  rw [values,w.blind s r,Word.decode]

end FastLDMI.Blocking.Ladder
