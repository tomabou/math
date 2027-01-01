import FastLDMI.Blocking.Places

/-! Passage from surviving record coordinates to the physical coordinates.
The directions are projective, including in characteristic two. -/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {U V K : Type} [Field K] [DecidableEq U] [DecidableEq V]
    {l : Ladder V U} {p : Places U V} {c : V} {x y : U} {T P : Finset U}
    {R : Records U K} {rows : U → Word V K} {r : V → ℕ} {u : V → V → K}

def Matches (l : Ladder V U) (P : Finset U) (rows : U → Word V K) (u : V → V → K) :=
  ∀ ⦃c x⦄, l.Last P c x → Ray (values rows x) (u c)

def Fixed (l : Ladder V U) (r : V → ℕ) (u : V → V → K) :=
  ∀ i ∉ l.lit r, u i = basis i

theorem Values.direction (v : l.Values rows p) (w : l.Wiring R rows) (n : l.Names p)
    (d : l.Closed P) (t : T ⊆ l.sources) (f : l.Fixed (l.span P) u) (m : l.Matches P rows u)
    (hx : x ∈ l.kept T P) : Ray (values rows x) (u (p.label x)) := by
  by_cases e : p.label x ∈ l.lit (l.span P)
  · exact m ((n.active d w t hx).mp e)
  rw [f _ e]
  rcases (d.kept w t).mp hx with ⟨i,_⟩|⟨c,k,rfl⟩|⟨c,s⟩
  · rw [v.source (t i)]
  · rw [v.enter ⟨k.1,k.2.1.trans_le (span_le ..)⟩ k.2.2,k.named n]
  exact False.elim (e (by rw [s.named n]; exact lit_mem.mpr s.block))

theorem Closed.matches (d : l.Closed P) (w : l.Wiring R rows) :
    ∃ u, l.Fixed (l.span P) u ∧ l.Matches P rows u := by
  classical
  have atEach (c : V) : ∃ v : V → K,
      (c ∉ l.lit (l.span P) → v = basis c) ∧ ∀ x, l.Last P c x → Ray (values rows x) v := by
    by_cases h : c ∈ l.lit (l.span P)
    · obtain ⟨y,m⟩ := d.last w (lit_mem.mp h).1 (lit_mem.mp h).2
      exact ⟨_,fun k => (k h).elim,fun _ s => by rw [s.unique d m]⟩
    exact ⟨basis c,fun _ => rfl,fun _ s => (h (lit_mem.mpr s.block)).elim⟩
  choose u f g using atEach
  exact ⟨u,f,fun c x => g c x⟩

theorem fixed_eq (l : Ladder V U) (p : Places U V) (T : Finset U)
    (e : ∀ i ∈ l.blocks, l.span P i = r i) :
    l.lit (l.span P) = l.lit r ∧ l.area p T (l.span P) = l.area p T r := by
  have f : l.lit (l.span P) = l.lit r := by
    apply filter_congr
    intro i hi
    rw [e i hi]
  exact ⟨f,by simp only [area,leads,f]⟩

variable [Fintype U] [Fintype V] {B : Mat V K} {z : Option (V → K)}

theorem Active.iff_dressed (a : l.Active T P) (w : l.Wiring R rows)
    (n : l.Names p) (v : l.Values rows p) (t : T ⊆ l.sources)
    (paired : Paired R.m P) (sub : P ⊆ R.E) (b : Alt B) (ph : l.Physical R rows B)
    (f : l.Fixed (l.span P) u) (m : l.Matches P rows u) :
    Observes R.A (values rows) (T ∪ P) z ↔ Dressed B u (l.area p T (l.span P)) z := by
  let g : U → V → K := u ∘ p.label
  have q : ∀ i ∈ l.kept T P, Ray (values rows i) (g i) :=
    fun _ h => v.direction w n a.toClosed t f m h
  rw [a.display w t paired sub b ph,dressed_rays b q]
  exact observes_relabel (n.relabel a.toClosed w t) (pull_alt b g) (pull_alt b u)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)

structure Signal (l : Ladder V U) (p : Places U V) (T : Finset U) (B : Mat V K)
    (r : V → ℕ) (z : Option (V → K)) (u : V → V → K) : Prop where
  outside : l.Fixed r u
  works : Dressed B u (l.area p T r) z

theorem Wiring.read (w : l.Wiring R rows) (n : l.Names p) (v : l.Values rows p)
    (t : T ⊆ l.sources) (paired : Paired R.m P) (sub : P ⊆ R.E)
    (b : Alt B) (ph : l.Physical R rows B)
    (h : Observes R.A (values rows) (T ∪ P) z) :
    l.Active T P ∧ ∃ u, l.Signal p T B (l.span P) z u ∧ l.Matches P rows u := by
  have a := w.activate t paired sub h
  obtain ⟨u,f,m⟩ := a.matches w
  exact ⟨a,u,⟨f,(a.iff_dressed w n v t paired sub b ph f m).mp h⟩,m⟩

omit [DecidableEq U] [Fintype U] in
theorem Signal.nonzero (s : l.Signal p T B r z u) (b : Alt B) (h : c ∈ l.lit r) :
    ∃ i, u c i ≠ 0 := by
  have m : c ∈ l.area p T r := mem_union_right _ h
  obtain ⟨q,e,_⟩ := s.works.request b m
  by_contra! a
  exact e (by simp [test,a])

end FastLDMI.Blocking.Ladder
