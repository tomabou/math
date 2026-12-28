import GMP.Cluster.Rake.Frame

/-!
# Stability of boundary certificates under merging
-/

namespace GMP.Cluster.Rake

variable {N i x y z e : ℕ} {a : Slots} {L M : Labels} {f : Shape}

theorem Moved.owned (m : Moved a L M x y) : (L y).region ⊆ (M x).region := by
  rw [m.main]
  exact Set.subset_union_right

theorem Moved.retain (m : Moved a L M x y) (h : Arbor N a)
    (q : Legal a x y) (pos : 0 < i) (live : Live a z) (ny : z ≠ y)
    (inside : included a L z e) : included (change a x y i) M z e := by
  rcases inside with hit|⟨w,edge,hit⟩
  · exact .inl (m.more z live ny hit)
  by_cases same : w = y
  · subst w
    obtain rfl := h.unique _ _ _ edge q.child
    exact .inl (m.owned hit)
  exact .inr ⟨w,(h.arc q pos z w).mpr ⟨ny,.inl ⟨edge,same⟩⟩,
    m.more w (h.below _ _ edge).2 same hit⟩

theorem Moved.shift (m : Moved a L M x y) (h : Arbor N a)
    (q : Legal a x y) (pos : 0 < i) (inside : included a L y e) :
    included (change a x y i) M x e := by
  rcases inside with hit|⟨w,edge,hit⟩
  · exact .inl (m.owned hit)
  have xy := (h.below _ _ q.child).1.ne
  obtain ⟨lt,l⟩ := h.below _ _ edge
  exact .inr ⟨w,(h.arc q pos x w).mpr ⟨xy,.inr ⟨rfl,edge⟩⟩,m.more _ l lt.ne' hit⟩

theorem Frame.moved_low (p : Frame N f a L) (h : Arbor N a) (q : Legal a x y)
    (pos : 0 < i) (m : Moved a L M x y) (live : Live (change a x y i) z) :
    (M z).low = 0 ↔ (change a x y i z).left = 0 := by
  obtain ⟨lz,ny⟩ := (h.live_change q pos _).mp live
  by_cases nx : z = x
  · subst z
    rw [m.main,changed]
    by_cases unary : (a x).right = 0
    · rw [replace,ite_eq_left unary]
      simp only [Band.join,rake,unary,ne_eq,not_true_eq_false,decide_false,
        Bool.false_eq_true,ite_false]
      exact p.low _ (h.below _ _ q.child).2
    rw [replace,ite_eq_right unary]
    change _ ↔ sibling (a x) y = 0
    have mid := p.live_low h q.child
    have other := (h.sibling q.child unary).1.2.1.ne'
    simp [Band.join,mid,rake,unary,other]
  rw [m.rest _ lz nx ny,unchanged nx ny]
  exact p.low _ lz

theorem Frame.moved_cover (p : Frame N f a L) (h : Arbor N a) (q : Legal a x y)
    (pos : 0 < i) (m : Moved a L M x y) (live : Live (change a x y i) z)
    (nz : (M z).low ≠ 0) (ev : Valid N e) (touch : contact f e (M z).low) :
    included (change a x y i) M z e := by
  obtain ⟨lz,ny⟩ := (h.live_change q pos _).mp live
  by_cases nx : z = x
  · subst z
    rw [m.main] at nz touch
    by_cases unary : (a x).right = 0
    · simp [Band.join,rake,unary] at nz touch
      exact m.shift h q pos (p.cover _ (h.below _ _ q.child).2 nz _ ev touch)
    simp [Band.join,rake,unary] at nz touch
    exact m.retain h q pos lz ny (p.cover _ lz nz _ ev touch)
  rw [m.rest _ lz nx ny] at nz touch
  exact m.retain h q pos lz ny (p.cover _ lz nz _ ev touch)

theorem Frame.merged (p : Frame N f a L) (h : Arbor N a) (q : Legal a x y)
    (pos : 0 < i) (m : Moved a L M x y) : Frame N f (change a x y i) M := by
  have live := h.live_change q pos
  refine ⟨?_,?_,fun _ l => p.moved_low h q pos m l,
    fun _ _ ch => p.moved_link h q pos m ch,?_,?_⟩
  · intro z hz
    obtain ⟨lz,ny⟩ := (live _).mp hz
    by_cases eq : z = x
    · rw [eq,m.main]; exact p.combine h q
    rw [m.rest _ lz eq ny]
    exact p.exact _ lz
  · intro z hz
    obtain ⟨lz,ny⟩ := (live _).mp hz
    rw [m.top _ lz ny]
    exact p.top _ lz
  · intro u hu v hv ne
    obtain ⟨lu,uy⟩ := (live _).mp hu
    obtain ⟨lv,vy⟩ := (live _).mp hv
    by_cases ux : u = x
    · subst u
      exact p.separate h q m lv ne.symm vy
    by_cases vx : v = x
    · subst v
      exact (p.separate h q m lu ux uy).symm
    rw [m.rest _ lu ux uy,m.rest _ lv vx vy]
    exact p.apart _ lu _ lv ne
  exact fun _ hz ne _ ev touch => p.moved_cover h q pos m hz ne ev touch

end GMP.Cluster.Rake
