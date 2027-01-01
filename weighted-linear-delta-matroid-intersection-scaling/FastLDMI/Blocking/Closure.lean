import FastLDMI.Blocking.Ladder

/-!
In an observable selection the entrances of each block form an
initial segment. For the width lemma we also apply this fact with
two visible positions deleted, which leaves the forced rows intact.
-/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U]
    {l : Ladder C U} {c b : C} {k j : ℕ} {x y : U} {P T S : Finset U}
    {R : Records U K} {rows : U → Word V K}

theorem Wiring.nonprivate (w : l.Wiring R rows) (e : x ∈ l.q.base)
    (p : y ∈ R.E) (a : Edge R.A x y) : y ∈ l.q.base := by
  rw [w.partition,Selector.quad] at p
  rcases mem_union.mp p with p|p
  · exact p
  obtain ⟨u,hu,rfl⟩ := mem_image.mp p
  have b := R.alt.flip a
  rcases mem_union.mp hu with d|d
  · obtain ⟨i,hi,_,h⟩ := w.entrance d _ b
    rw [h] at e
    exact False.elim (w.privateSlot (Selector.right hi) e)
  rw [(w.exit d _).mp b] at e
  exact False.elim (w.privateSlot (Selector.left (w.inX d)) e)

structure Active (l : Ladder C U) (T P : Finset U) : Prop extends l.Closed P where
  start : ∀ ⦃c⦄, c ∈ l.blocks → 0 < l.span P c → ∀ ⦃x⦄, l.inherited c = some x → x ∈ T

variable [DecidableEq V] [Fintype U] [Fintype V] {z : Option (V → K)}

theorem Wiring.prefix (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (p : Paired R.m P) (sub : P ⊆ R.E) (v : S ⊆ T ∪ P)
    (r : ∀ i ∈ P, rows i = none → i ∈ S)
    (h : Observes R.A (values rows) S z) : l.Active T P := by
  have a : l.q.Private R.m P S := by
    intro i hi
    exact ⟨fun u => (w.toMap.screen p (w.external.mono_left t) i hi).mp (v u),
      fun e => r _ (p.mem e) (w.hidden hi)⟩
  have c := w.toMap.select a h
  have next {c k} (s : l.Stage c k) (e : l.atStep c k ∈ P) (n : l.Needs c k) :
      ∃ y ∈ T ∪ P, l.link c k y := by
    obtain ⟨y,m,f⟩ := h.row R.alt (r _ e (w.blind s n)) (by
      rw [values,w.blind s n,Word.decode])
    have ok : y ∈ l.sources ∪ l.q.base := by
      rcases mem_union.mp (v m) with u|u
      · exact mem_union_left _ (t u)
      exact mem_union_right _ (w.nonprivate (Selector.left (w.whereX s)) (sub u) f)
    exact ⟨_,v m,(w.contacts s n _ ok).mp f⟩
  have d : l.Closed P := by
    refine ⟨c,?_⟩
    intro c' k s e
    obtain ⟨y,m,f⟩ := next s e (needs_succ ..)
    have py := (mem_union.mp m).resolve_left (fun a => w.no_Y (t a) f.1)
    rw [← f.2]
    exact c.mem py f.1
  refine ⟨d,?_⟩
  intro c' h' g x eq
  obtain ⟨s,e⟩ := d.prepared h' g
  obtain ⟨y,m,f⟩ := next s e (.inr (by rw [eq]; simp))
  have yx := Option.some.inj (f.symm.trans eq)
  subst y
  exact (mem_union.mp m).resolve_right (fun u => disjoint_left.mp w.external
    (w.tip h' eq) (sub u))

theorem Wiring.activate (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (p : Paired R.m P) (sub : P ⊆ R.E)
    (h : Observes R.A (values rows) (T ∪ P) z) : l.Active T P :=
  w.prefix t p sub Subset.rfl (fun _ e _ => mem_union_right _ e) h

theorem Wiring.closed_gold (w : l.Wiring R rows) {u : ℤ}
    (g : R.Gold u x y P) (e : rows x ≠ none) (f : rows y ≠ none) :
    l.Closed P := by
  have v : P \ {x,y} ⊆ (∅:Finset U) ∪ P := by grind
  have h : Observes R.A (values rows) (P \ {x,y}) none := g.reg
  exact (w.prefix (empty_subset _) g.group.pairs g.group.sub v
    (fun i hi u => by grind) h).toClosed

end FastLDMI.Blocking.Ladder
