import Rank2.Internal.AuditSeeds

/-! Relating the explicit parent arrays to the sparse graph certificates
used in the comparison proof. The undirected tree is represented only by
its parent pointers. Each pointer accounts for at most two oriented edges. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal Internal.Cut
open scoped Classical

variable {m : ℕ} {E F : Relation m} {A X V : Set (Fin m)}
    {p : Parent m} {x y u v r a : Fin m}

def links (p : Parent m) := arcs p ∪ (arcs p).image Prod.swap

theorem links_iff (p : Parent m) (i j : Fin m) :
    Graph (links p) i j ↔ Graph (arcs p) i j ∨ Graph (arcs p) j i := by
  simp [Graph,links,Finset.mem_image,Prod.ext_iff,and_comm]

theorem links_symm (h : Graph (links p) u v) : Graph (links p) v u :=
  (links_iff ..).mpr ((links_iff ..).mp h).symm

theorem links_size (p : Parent m) : (links p).card ≤ 2*m := by
  have h := arcs_size p
  have hu := Finset.card_image_le (s := arcs p) (f := Prod.swap)
  exact (Finset.card_union_le ..).trans (by omega)

theorem Forest.link (f : Forest E A X p) (h : Graph (links p) u v) :
    u ∈ X ∧ v ∈ X ∧ (E u v ∨ E v u) := by
  rcases (links_iff ..).mp h with he|he
  · obtain ⟨hu,hv,h⟩ := f.arrow he
    exact ⟨hu,hv,.inl h⟩
  · obtain ⟨hv,hu,h⟩ := f.arrow he
    exact ⟨hu,hv,.inr h⟩

theorem Forest.edge (f : Forest E A X p) (hs : ∀ i ∈ X, ∀ j ∈ X, E i j → E j i)
    (h : Graph (links p) u v) : E u v := by
  obtain ⟨hu,hv,he⟩ := f.link h
  exact he.elim id (hs _ hv _ hu)

def Forest.span (f : Forest E {x} X p) : Span X where
  arcs := links p
  size := links_size p
  symm := fun h => links_symm h
  inside := fun h => (f.link h).1
  linked := (f.reaches.mono (F := Graph (links p))
    fun _ _ he => (links_iff ..).mpr (.inl he)).connected (f.roots rfl)
    (fun _ _ _ _ h => links_symm h)

def Forest.net (f : Forest E {x,y} {r}ᶜ p) : Net x r y :=
  ⟨arcs p,arcs_size p,f.reaches⟩

theorem Forest.graft (f : Forest E {x} X p) (hu : u ∈ X) (hv : v ∉ X) :
    Forest (Join f.span u v) {x} (insert v X) (Function.update p v u) := by
  have hb : Forest (Join f.span u v) {x} X p := by
    refine ⟨f.roots,f.off,f.fixed,f.up,?_,f.reaches⟩
    intro i hi
    exact .inl ((links_iff ..).mpr (.inl ((arc_iff ..).mpr ⟨rfl,hi⟩)))
  have ht : write p u {v} = Function.update p v u := by
    funext j
    by_cases hj : j = v <;> simp [write,hj]
  have hm := hb.expand (U := {v}) hu (fun _ e => e.symm ▸ hv) (by
    rintro j (rfl : j = v)
    exact .inr (.inl ⟨rfl,rfl⟩))
  rwa [ht,Set.union_comm,Set.singleton_union] at hm

theorem Forest.graft_edges (f : Forest E {x} X p) (hu : u ∈ X) (hv : v ∉ X)
    (h : Graph (links (Function.update p v u)) a r) : Join f.span u v a r := by
  apply (f.graft hu hv).edge _ h
  intro i _ j _ e
  rcases e with e|e|e
  · exact .inl (f.span.symm e)
  · exact .inr (.inr e.symm)
  exact .inr (.inl e.symm)

variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

theorem net_parent (g : Gauge K) (o : Fin m) (hr : Reaches {r}ᶜ {x,y} E)
    (hx : x ≠ r) (hy : y ≠ r) :
    ∃ (p : Parent m) (N : Net x r y), Cost g (parents o) (input E {r}ᶜ {x,y}) p (work m) 0 ∧
      N.arcs = arcs p ∧ ∀ i j, (i,j) ∈ N.arcs → E i j := by
  obtain ⟨p,f,hp⟩ := parents_ok g o hr
    (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  exact ⟨p,f.net,hp,rfl,fun _ _ h => (f.arrow h).2.2⟩

theorem span_parent (g : Gauge K) (o x : Fin m) (hx : x ∈ X)
    (hc : Star.Spread E X) (hs : ∀ i ∈ X, ∀ j ∈ X, E i j → E j i) :
    ∃ (p : Parent m) (T : Span X), Cost g (parents o) (input E X {x}) p (work m) 0 ∧
      T.arcs = links p ∧ Forest E {x} X p ∧ ∀ i j, (i,j) ∈ T.arcs → E i j := by
  have hr : Reaches X {x} E := fun T ht hxt he =>
    hc.edge ht ⟨x,hxt (by simp)⟩ he
  obtain ⟨p,f,hp⟩ := parents_ok g o hr (Set.singleton_subset_iff.mpr hx)
  exact ⟨p,f.span,hp,rfl,f,fun _ _ h => f.edge hs h⟩

theorem reroot (g : Gauge K) (o x : Fin m) (hx : x ∈ X) (T : Span X) :
    ∃ p : Parent m, Cost g (parents o) (input (Graph T.arcs) X {x}) p (work m) 0 ∧
      Forest (Graph T.arcs) {x} X p := by
  obtain ⟨p,_,hp,_,hf,_⟩ := span_parent g o x hx T.linked (fun _ _ _ _ h => T.symm h)
  exact ⟨p,hp,hf⟩

end Rank2.Audit.Grow
