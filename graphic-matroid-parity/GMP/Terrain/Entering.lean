import GMP.Terrain.Basis

/-!
# The entering edge of each vertex

Besides its preorder, the traversal retains the row index at which it
writes each vertex's interval. This index is a permanent edge name.
-/

namespace GMP.Terrain

open GMP.Tree GMP.Cost

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {w : Stage n m} {M : Machine} {a : Array Row} {v : Array Node}

def entry (v : Array Node) (x : Fin n) := (node v x).2.2

def Entering (p : Chart G s a) (v : Array Node) :=
  ∀ x, ∃ b, (p.rank x).val < b ∧ row a (entry v x) = (true,(p.rank x).val,b)

theorem entering (h : Finished G (Instance.positions s) w M)
    (rows : Marked G s w M.rows (2*m) a) :
    ∃ p : Chart G s a, Entering p M.nodes := by
  obtain ⟨p,index⟩ := h.indexed rows
  refine ⟨p,?_⟩
  intro x
  obtain ⟨rank,key⟩ := h.stored.known x (h.all x).1
  rw [entry,index,rank,key]
  exact ⟨_,(h.bound x).1,h.kept rows x⟩

theorem traversal (forest : G.Feasible s) :
    let z := Tree.index (board G s)
    z.1.2.size = n ∧ ∃ a, ∃ p : Chart G s a, Entering p z.1.2 := by
  obtain ⟨⟨q,offers,sz,rep⟩,_⟩ := adjacency_spec G s
  obtain ⟨⟨w,h⟩,_⟩ := traverse_spec forest offers sz rep
  obtain ⟨rows,_⟩ := finish_spec h
  simp only [Tree.index,Cost.bind,params_eq]
  exact ⟨h.stored.size,_,entering h rows⟩

theorem Entering.inj {p : Chart G s a} (h : Entering p v) :
    Function.Injective (entry (n := n) v) := by
  intro x y eq
  obtain ⟨_,_,l⟩ := h x
  obtain ⟨_,_,r⟩ := h y
  rw [eq,r] at l
  exact p.rank.injective (Fin.ext (congrArg (fun t : Row => t.2.1) l.symm))

end GMP.Terrain
