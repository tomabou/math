import FastLDMI.Blocking.Rebuild

/-!
The name of a block is the physical coordinate retained for its
output. Its mate is the physical left coordinate. An inherited start
uses the same physical coordinate as the output of the inheriting
child, and the two can never be present simultaneously after peeling.
-/

namespace FastLDMI.Blocking

structure Places (U V : Type) where
  label : U → V
  mate : V → V

namespace Ladder
open LDMI Finset Layers

variable {U V K : Type} [Field K] [DecidableEq U] [DecidableEq V]
    {l : Ladder V U} {p : Places U V} {c b : V} {x y : U} {k : ℕ} {T P : Finset U}
    {R : Records U K} {rows : U → Word V K} {r : V → ℕ}

structure Names (l : Ladder V U) (p : Places U V) : Prop where
  source : ∀ ⦃i j⦄, i ∈ l.sources → j ∈ l.sources → p.label i = p.label j → i = j
  sourceMate : ∀ ⦃i⦄, i ∈ l.sources → ∀ ⦃c⦄, c ∈ l.blocks → p.label i ≠ p.mate c
  sourceName : ∀ ⦃i⦄, i ∈ l.sources → ∀ ⦃c⦄, c ∈ l.blocks →
    (p.label i = c ↔ l.inherited c = some i)
  apart : ∀ ⦃c b⦄, c ∈ l.blocks → b ∈ l.blocks → p.mate c ≠ b
  inject : ∀ ⦃c b⦄, c ∈ l.blocks → b ∈ l.blocks → p.mate c = p.mate b → c = b
  enter : ∀ ⦃c⦄, l.Stage c 0 → l.inherited c = none → p.label (l.atStep c 0) = p.mate c
  leave : ∀ ⦃c k⦄, l.Stage c k → ∀ ⦃x⦄, l.Pick c k x → p.label x = c

structure Values (l : Ladder V U) (rows : U → Word V K) (p : Places U V) : Prop where
  source : ∀ ⦃x⦄, x ∈ l.sources → values rows x = basis (p.label x)
  enter : ∀ ⦃c⦄, l.Stage c 0 → l.inherited c = none →
    values rows (l.atStep c 0) = basis (p.mate c)

def lit (l : Ladder V U) (r : V → ℕ) := l.blocks.filter fun c => 0 < r c

def leads (l : Ladder V U) (r : V → ℕ) :=
  (l.lit r).filter fun c => l.inherited c = none

def area (l : Ladder V U) (p : Places U V) (T : Finset U) (r : V → ℕ) :=
  T.image p.label ∪ (l.leads r).image p.mate ∪ l.lit r

omit [DecidableEq U] [DecidableEq V] in
@[simp] theorem lit_mem : c ∈ l.lit r ↔ c ∈ l.blocks ∧ 0 < r c := mem_filter

omit [DecidableEq U] [DecidableEq V] in
@[simp] theorem leads_mem :
    c ∈ l.leads r ↔ c ∈ l.blocks ∧ 0 < r c ∧ l.inherited c = none := by
  simp only [leads,mem_filter,lit_mem,and_assoc]

omit [DecidableEq U] in
theorem area_mem :
    c ∈ l.area p T r ↔ (∃ x ∈ T, p.label x = c) ∨
      (∃ b ∈ l.leads r, p.mate b = c) ∨ c ∈ l.lit r := by
  simp only [area,mem_union,mem_image,or_assoc]

omit [DecidableEq V] in
theorem span_leads : c ∈ l.leads (l.span P) ↔ l.Lead P c := leads_mem

omit [DecidableEq V] in
theorem Last.named (m : l.Last P c x) (n : l.Names p) : p.label x = c := by
  obtain ⟨k,f,_⟩ := m
  exact n.leave f.stage ⟨f.pos,f.eq⟩

omit [DecidableEq V] in
theorem Lead.named (m : l.Lead P c) (n : l.Names p) : p.label (l.atStep c 0) = p.mate c :=
  n.enter ⟨m.1,m.2.1.trans_le (span_le ..)⟩ m.2.2

omit [DecidableEq V] in
theorem Names.stable (n : l.Names p) (t : T ⊆ l.sources) (m : x ∈ T) :
    p.label x ∈ l.lit (l.span P) ↔ l.Changed P x := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := lit_mem.mp h
    exact ⟨_,u,v,(n.sourceName (t m) u).mp rfl⟩
  rintro ⟨c,hc,h,f⟩
  rw [(n.sourceName (t m) hc).mpr f]
  exact lit_mem.mpr ⟨hc,h⟩

omit [DecidableEq U] [DecidableEq V] in
theorem Names.blank (n : l.Names p) (m : c ∈ l.blocks) (r : V → ℕ) :
    p.mate c ∉ l.lit r := fun h => n.apart m (lit_mem.mp h).1 rfl

omit [DecidableEq V] in
theorem Names.active (n : l.Names p) (d : l.Closed P) (w : l.Wiring R rows)
    (t : T ⊆ l.sources) (m : x ∈ l.kept T P) :
    p.label x ∈ l.lit (l.span P) ↔ l.Last P (p.label x) x := by
  constructor
  · intro h
    rcases (d.kept w t).mp m with ⟨u,e⟩|⟨c,k,rfl⟩|⟨c,f⟩
    · exact False.elim (e ((n.stable t u).mp h))
    · rw [k.named n] at h
      exact False.elim (n.blank k.1 _ h)
    rw [f.named n]
    exact f
  exact fun e => lit_mem.mpr e.block

omit [DecidableEq V] in
theorem Names.injective (n : l.Names p) (d : l.Closed P) (w : l.Wiring R rows)
    (t : T ⊆ l.sources) (m : x ∈ l.kept T P) (v : y ∈ l.kept T P) (e : p.label x = p.label y) :
    x = y := by
  by_cases on : p.label x ∈ l.lit (l.span P)
  · have f := (n.active d w t m).mp on
    rw [e] at on f
    exact f.unique d ((n.active d w t v).mp on)
  have off : p.label y ∉ l.lit (l.span P) := e ▸ on
  have split {z : U} (q : z ∈ l.kept T P) (h : p.label z ∉ l.lit (l.span P)) :
      z ∈ T ∨ ∃ c, l.Lead P c ∧ l.atStep c 0 = z := by
    rcases (d.kept w t).mp q with a|a|⟨c,u⟩
    · exact .inl a.1
    · exact .inr a
    exact False.elim (h (by rw [u.named n]; exact lit_mem.mpr u.block))
  rcases split m on with a|⟨c,k,rfl⟩ <;> rcases split v off with b|⟨j,u,rfl⟩
  · exact n.source (t a) (t b) e
  · exact False.elim (n.sourceMate (t a) u.1 (e.trans (u.named n)))
  · exact False.elim (n.sourceMate (t b) k.1 (e.symm.trans (k.named n)))
  have eq := n.inject k.1 u.1 ((k.named n).symm.trans (e.trans (u.named n)))
  rw [eq]

theorem Names.relabel (n : l.Names p) (d : l.Closed P) (w : l.Wiring R rows)
    (t : T ⊆ l.sources) : Relabel (l.kept T P) (l.area p T (l.span P)) p.label where
  mem x h := by
    rw [area_mem]
    rcases (d.kept w t).mp h with ⟨u,e⟩|⟨c,k,rfl⟩|⟨c,f⟩
    · exact .inl ⟨x,u,rfl⟩
    · exact .inr (.inl ⟨c,span_leads.mpr k,(k.named n).symm⟩)
    exact .inr (.inr (by rw [f.named n]; exact lit_mem.mpr f.block))
  inj _ _ := n.injective d w t
  onto c h := by
    have right (e : c ∈ l.lit (l.span P)) : ∃ x ∈ l.kept T P, p.label x = c := by
      obtain ⟨u,k⟩ := lit_mem.mp e
      obtain ⟨x,f⟩ := d.last w u k
      exact ⟨x,f.kept w T,f.named n⟩
    rcases area_mem.mp h with ⟨x,m,rfl⟩|⟨b,u,rfl⟩|e
    · by_cases k : l.Changed P x
      · exact right ((n.stable t m).mpr k)
      exact ⟨x,(w.source_kept t m).mpr k,rfl⟩
    · have v := span_leads.mp u
      exact ⟨_,v.kept w d T,v.named n⟩
    exact right e

end Ladder
end FastLDMI.Blocking
