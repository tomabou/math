import GMP.Tree.Sorted

/-!
# The persistent map from original vertices to preorder ranks

The chart records already give endpoint ranks of nontree input edges.
The path probes here may also use arbitrary permanent tour tokens.
Keep the vertex array from the deterministic traversal for such probes.
-/

namespace GMP.Tree

open GMP.Cost GMP.Reduction.ArrayCode

def index (b : Outer.Board) : Run (Outer.Board × Array Node) :=
  Cost.bind (adjacency b) fun q =>
  Cost.bind (params b) fun p =>
  let a := traverse p.1 p.2.1 p.2.2.1 p.2.2.2 q
  ((b,a.1.nodes),a.2)

theorem checkedIndex {F : Type} [Field F] [DecidableEq F] : Checked F index := by
  have mv : Move F (fun z : (Outer.Board × Links) × Params => (z.1.1,z.2,z.1.2)) := by
    certify_cost
  have out : Move F (fun z : Outer.Board × Machine => (z.1,z.2.nodes)) := by certify_cost
  exact .pipe checkedAdjacency (.bind (.input (.fst .arg) exprParams)
    (.output (.input mv (.frame checkedTraverse)) out))

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
    {w : Stage n m} {a : Machine} {z : Array Row}

def Indexed (chart : Chart G s z) (v : Array Node) :=
  ∀ x, (chart.rank x).val = (node v x).1

theorem Finished.indexed (h : Finished G (Instance.positions s) w a)
    (p : Marked G s w a.rows (2*m) z) : ∃ chart : Chart G s z, Indexed chart a.nodes := by
  obtain ⟨rank,hr⟩ := h.ranks
  let vertex := fun e he => Classical.choose (h.hit e he)
  have name (e) (he) : w.k (vertex e he) = inputId e :=
    Classical.choose_spec (h.hit e he)
  let cut := fun e => if he : e ∈ Instance.positions s then w.t.span (vertex e he) else (0,0)
  have cut_eq (e) (he) : cut e = w.t.span (vertex e he) := dite_eq_left he
  have comps := h.sound.components
  rw [h.exact] at comps
  refine ⟨⟨w.c,comps,h.sound.colors.fixed,h.sound.colors.maximal,rank,cut,w.t.span,
    p.size,h.blank_at p _ (.inl rfl),fun _ hi => h.blank_at p _ (.inr hi),?_,?_,?_,
    h.inactive p,?_,fun x _ => h.bound x,?_,?_,?_⟩,
    fun x => (hr x).trans (h.stored.known x (h.all x).1).1.symm⟩
  · intro e he
    rw [cut_eq e he,← name e he]
    exact h.kept p _
  · intro e he
    rw [p.other e he (slot_lt e),hr,hr]
    rfl
  · intro x root
    rw [← h.sound.tickets.root x (h.all x).1 root,h.kept p]
  · intro e he
    rw [cut_eq e he]
    exact h.bound _
  · intro v root x
    rw [hr,← Tour.final_below h.nil]
    exact h.sound.colors.root_mem root (h.all _).1 (h.all _).1
  · intro e he v root
    rw [cut_eq e he,hr,← Tour.final_below h.nil]
    have child := (h.sound.tickets.lookup_input (h.all _).1 (name e he)).1
    exact h.sound.colors.excludes h.sound.ord child (h.all _).1 (h.all _).1 root
  · intro e he f hf
    rw [cut_eq e he,hr,hr,crosses,← Tour.final_below h.nil,← Tour.final_below h.nil]
    change splits G w.t (vertex e he) f ↔ e = f
    rw [h.sound.cut _ (h.all _).1 f (h.exact.symm ▸ hf),name e he]
    exact inputId_injective.eq_iff

def Named (G : Instance (Fin n) (Fin m)) (s : Finset (Fin m))
    (z : Array Row) (v : Array Node) := ∃ chart : Chart G s z, Indexed chart v

theorem index_spec (forest : G.Feasible s) :
    (index (board G s)).1.1 = board G s ∧
    Named G s (setup (board G s)).1.2 (index (board G s)).1.2 ∧
      (index (board G s)).2 ≤ 52 + 57*n + 224*m := by
  obtain ⟨⟨q,offers,sz,rep⟩,c₁⟩ := adjacency_spec G s
  obtain ⟨⟨w,h⟩,c₂⟩ := traverse_spec forest offers sz rep
  obtain ⟨rows,_⟩ := finish_spec h
  simp only [index,setup,Cost.bind,params_eq,Reduction.ArrayCode.keep]
  have paid {a b : ℕ} (l : a ≤ 16+3*n+76*m) (r : b ≤ 14+54*n+102*m) :
      a+(18+b+1)+1 ≤ 52+57*n+224*m := by omega
  exact ⟨trivial,h.indexed rows,paid c₁ c₂⟩

end GMP.Tree
