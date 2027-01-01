import FastLDMI.Blocking.Consume

/-! Only the last exit survives, so extending a prefix never requires
changing the earlier choices of exits. -/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U]
    {l : Ladder C U} {c b : C} {i k j : ℕ} {x y u : U} {P T Q : Finset U}
    {R : Records U K} {rows : U → Word V K}

structure Exit (l : Ladder C U) (P : Finset U) (c : C) (k : ℕ) (y : U) : Prop where
  stage : l.Stage c k
  mem : y ∈ P
  pos : y ∈ l.q.Y
  eq : l.q.head y = l.atStep c k

def Last (l : Ladder C U) (P : Finset U) (c : C) (y : U) :=
  ∃ k, l.Exit P c k y ∧ k+1 = l.span P c

def Lead (l : Ladder C U) (P : Finset U) (c : C) :=
  c ∈ l.blocks ∧ 0 < l.span P c ∧ l.inherited c = none

def Changed (l : Ladder C U) (P : Finset U) (x : U) :=
  ∃ c ∈ l.blocks, 0 < l.span P c ∧ l.inherited c = some x

theorem Exit.early (e : l.Exit P c k y) (d : l.Closed P) : k < l.span P c :=
  (d.atStep e.stage).mp (by rw [← e.eq]; exact d.selected.mem e.mem e.pos)

theorem Exit.locate (e : l.Exit P c k y) (w : l.Wiring R rows) (v : l.Exit Q b j y) :
    c = b ∧ k = j := w.apartX e.stage v.stage (e.eq.symm.trans v.eq)

theorem Exit.unique (e : l.Exit P c k x) (d : l.Closed P) (v : l.Exit P c k y) : x = y :=
  d.selected.inj e.mem e.pos v.mem v.pos (e.eq.trans v.eq.symm)

omit [DecidableEq U] in
theorem Exit.later (e : l.Exit P c k x) (h : P ⊆ Q) : l.Exit Q c k x :=
  { e with mem := h e.mem }

theorem Closed.exit (d : l.Closed P) (w : l.Wiring R rows) (u : c ∈ l.blocks)
    (h : k < l.span P c) : ∃ y, l.Exit P c k y := by
  obtain ⟨s,m⟩ := d.prepared u h
  obtain ⟨y,a,b,e⟩ := d.selected.onto m (w.whereX s)
  exact ⟨y,s,a,b,e⟩

theorem Closed.last (d : l.Closed P) (w : l.Wiring R rows) (u : c ∈ l.blocks)
    (h : 0 < l.span P c) : ∃ y, l.Last P c y := by
  obtain ⟨y,a⟩ := d.exit w u (k := l.span P c - 1) (by omega)
  exact ⟨y,_,a,by omega⟩

theorem Last.block (a : l.Last P c x) : c ∈ l.blocks ∧ 0 < l.span P c := by
  obtain ⟨k,e,h⟩ := a
  exact ⟨e.stage.1,by omega⟩

theorem Last.unique (a : l.Last P c x) (d : l.Closed P) (v : l.Last P c y) : x = y := by
  obtain ⟨k,e,h⟩ := a
  obtain ⟨j,f,g⟩ := v
  have : k = j := by omega
  subst j
  exact e.unique d f

theorem Last.later (a : l.Last P c x) (h : P ⊆ Q) (e : l.span P c = l.span Q c) :
    l.Last Q c x := by
  obtain ⟨k,g,u⟩ := a
  exact ⟨k,g.later h,u.trans e⟩

theorem Last.pos (a : l.Last P c x) : x ∈ l.q.Y := by
  obtain ⟨_,g,_⟩ := a; exact g.pos

theorem Last.mem (a : l.Last P c x) : x ∈ P := by
  obtain ⟨_,g,_⟩ := a; exact g.mem

theorem Exit.taken (e : l.Exit P c k y) (w : l.Wiring R rows) :
    l.taken P y ↔ k+1 < l.span P c := by
  constructor
  · rintro ⟨b,j,u,h,v⟩
    cases j with
    | zero => exact False.elim (w.no_Y (w.tip u v) e.pos)
    | succ j =>
      have m : l.Stage b j := ⟨u,(Nat.lt_succ_self _).trans (h.trans_le (span_le ..))⟩
      obtain ⟨rfl,rfl⟩ := w.apartX m e.stage (v.2.symm.trans e.eq)
      exact h
  exact fun h => ⟨c,k+1,e.stage.1,h,e.pos,e.eq⟩

theorem Wiring.source_taken (w : l.Wiring R rows) (m : x ∈ l.sources) :
    l.taken P x ↔ l.Changed P x := by
  constructor
  · rintro ⟨c,k,u,h,f⟩
    cases k with
    | zero => exact ⟨c,u,h,f⟩
    | succ k => exact False.elim (w.no_Y m f.1)
  rintro ⟨c,u,h,f⟩
  exact ⟨c,0,u,h,f⟩

theorem Wiring.enter_hook (w : l.Wiring R rows) (s : l.Stage c k) :
    l.hook (l.atStep c k) ↔ l.Needs c k := by
  constructor
  · rintro ⟨b,j,m,n,e⟩
    obtain ⟨rfl,rfl⟩ := w.apartX s m e.symm
    exact n
  exact fun n => ⟨_,_,s,n,rfl⟩

theorem Last.kept (a : l.Last P c y) (w : l.Wiring R rows) (T : Finset U) : y ∈ l.kept T P := by
  obtain ⟨k,e,g⟩ := a
  exact kept_mem.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨e.mem,Selector.right e.pos⟩),
    fun m => disjoint_right.mp w.disjoint e.pos (w.hookX m),by rw [e.taken w]; omega⟩

theorem Lead.kept (a : l.Lead P c) (w : l.Wiring R rows) (d : l.Closed P) (T : Finset U) :
    l.atStep c 0 ∈ l.kept T P := by
  obtain ⟨s,m⟩ := d.prepared a.1 a.2.1
  exact kept_mem.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨m,Selector.left (w.whereX s)⟩),
    by rw [w.enter_hook s]; simp [Needs,a.2.2],fun e => w.free e (w.whereX s)⟩

theorem Wiring.source_kept (w : l.Wiring R rows) (t : T ⊆ l.sources) (m : x ∈ T) :
    x ∈ l.kept T P ↔ ¬l.Changed P x := by
  rw [kept_mem,w.source_taken (t m)]
  exact and_iff_right (mem_union_left _ m) |>.trans
    (and_iff_right (fun e => w.no_X (t m) (w.hookX e)))

theorem Closed.kept (d : l.Closed P) (w : l.Wiring R rows) (t : T ⊆ l.sources) :
    x ∈ l.kept T P ↔
    (x ∈ T ∧ ¬l.Changed P x) ∨
    (∃ c, l.Lead P c ∧ l.atStep c 0 = x) ∨
    (∃ c, l.Last P c x) := by
  constructor
  · intro m
    obtain ⟨v,a,b⟩ := kept_mem.mp m
    rcases mem_union.mp v with u|u
    · exact .inl ⟨u,(w.source_kept t u).mp m⟩
    obtain ⟨xp,hx⟩ := mem_inter.mp u
    rcases mem_union.mp hx with z|z
    · obtain ⟨c,k,s,rfl⟩ := w.allX _ z
      rw [w.enter_hook s] at a
      have i : k = 0 := by by_contra u; exact a (.inl u)
      subst k
      have e : l.inherited c = none := by by_contra q; exact a (.inr q)
      exact .inr (.inl ⟨c,⟨s.1,(d.atStep s).mp xp,e⟩,rfl⟩)
    obtain ⟨c,k,s,e⟩ := w.allX _ (w.inX z)
    have f : l.Exit P c k x := ⟨s,xp,z,e.symm⟩
    rw [f.taken w] at b
    have := f.early d
    exact .inr (.inr ⟨c,k,f,by omega⟩)
  rintro (⟨m,q⟩|⟨c,a,rfl⟩|⟨c,v⟩)
  · exact (w.source_kept t m).mpr q
  · exact a.kept w d T
  exact v.kept w T

end FastLDMI.Blocking.Ladder
