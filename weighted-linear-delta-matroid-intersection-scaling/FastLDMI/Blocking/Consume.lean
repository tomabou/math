import FastLDMI.Blocking.Hooks

/-! The regular subproblem left after removing both kinds of forced pair. -/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U] [DecidableEq V]
    {l : Ladder C U} {x y i : U} {P T S : Finset U} {f : U → U}
    {R : Records U K} {rows : U → Word V K} {B : Mat V K}

theorem Active.targets (a : l.Active T P) (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (g : Pendant R.A (values rows) (l.raw T P) (l.hooks P) f)
    (e : y ∈ l.raw T P) : y ∈ (l.hooks P).image f ↔ l.taken P y := by
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    obtain ⟨c,k,u,r,_,v⟩ := w.tether t a hx e (g.edge hx)
    exact ⟨c,k,u,r,v⟩
  rintro ⟨c,k,u,r,v⟩
  obtain ⟨s,p⟩ := a.prepared u r
  have n := w.needed v
  have m : l.atStep c k ∈ l.hooks P := hooks_mem.mpr ⟨p,c,k,s,n,rfl⟩
  exact mem_image.mpr ⟨_,m,(g.leaf m _ e ((w.contacts s n _ (w.raw_sub t e)).mpr v)).symm⟩

theorem Active.residual (a : l.Active T P) (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (g : Pendant R.A (values rows) (l.raw T P) (l.hooks P) f) :
    l.raw T P \ (l.hooks P ∪ (l.hooks P).image f) = l.kept T P := by
  ext x
  rw [mem_sdiff,mem_union,kept_mem,hooks_mem]
  by_cases e : x ∈ l.raw T P
  · have px : l.hook x → x ∈ P := fun k => w.pullback t e (Selector.left (w.hookX k))
    rw [a.targets w t g e]
    tauto
  tauto

variable [Fintype V]

def Physical (l : Ladder C U) (R : Records U K) (rows : U → Word V K) (B : Mat V K) :=
  ∀ i ∈ l.sources ∪ l.q.base, ¬l.hook i →
  ∀ j ∈ l.sources ∪ l.q.base, ¬l.hook j →
    R.A i j = pull B (values rows) i j

variable [Fintype U] {z : Option (V → K)}

theorem Active.consume (a : l.Active T P) (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (p : Paired R.m P) (sub : P ⊆ R.E) :
    Observes R.A (values rows) (T ∪ P) z ↔ Observes R.A (values rows) (l.kept T P) z := by
  obtain ⟨f,g⟩ := a.pendant w t
  rw [← a.residual w t g]
  exact (w.toMap.shorten p sub (w.external.mono_left t) a.selected).trans (g.erase R.alt)

theorem Active.display (a : l.Active T P) (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (p : Paired R.m P) (sub : P ⊆ R.E)
    (b : Alt B) (h : l.Physical R rows B) :
    Observes R.A (values rows) (T ∪ P) z ↔ Dressed B (values rows) (l.kept T P) z := by
  apply (a.consume w t p sub).trans
  apply observes_congr R.alt (pull_alt b _) _ (fun _ _ => rfl)
  intro i hi j hj
  obtain ⟨m,r,_⟩ := kept_mem.mp hi
  obtain ⟨n,s,_⟩ := kept_mem.mp hj
  exact h i (w.raw_sub t m) r j (w.raw_sub t n) s

theorem Wiring.display (w : l.Wiring R rows) (t : T ⊆ l.sources)
    (p : Paired R.m P) (sub : P ⊆ R.E)
    (b : Alt B) (h : l.Physical R rows B) :
    Observes R.A (values rows) (T ∪ P) z ↔
      l.Active T P ∧ Dressed B (values rows) (l.kept T P) z := by
  constructor
  · intro g
    have a := w.activate t p sub g
    exact ⟨a,(a.display w t p sub b h).mp g⟩
  exact fun ⟨a,g⟩ => (a.display w t p sub b h).mpr g

end FastLDMI.Blocking.Ladder
