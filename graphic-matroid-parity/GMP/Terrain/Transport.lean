import GMP.Terrain.Entering

/-!
# Recovering the original chart's vertex ranks

For each vertex, read the left endpoint of its entering edge in the
original chart. It cannot exceed the original rank by cut invariance.
The left endpoints form a permutation. Summing all inequalities
therefore proves equality at every vertex.
-/

namespace GMP.Terrain

open GMP.Tree GMP.Cost

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Finset (Fin m)}
  {a b : Array Row} {v : Array Node} {p : Chart G s a} {high : ℕ → ℕ}

def recover (b : Array Row) (v : Array Node) (x : Fin n) := (row b (entry v x)).2.1

theorem Entering.bound (e : Entering p v) (hs : UMP.Independent G.matrix s)
    (q : Chart G s b) (order : Sorted n b high) (x : Fin n) :
    recover b v x ≤ (q.rank x).val ∧
      row b (entry v x) = (true,recover b v x,high (recover b v x)) := by
  obtain ⟨r,lt,old⟩ := e x
  have tree := same_tree hs p q
  obtain ⟨i,_,new⟩ := order.active _ (active p tree old)
  have inside := (same_cut p q tree old new x).mp ⟨le_rfl,lt⟩
  have eq : recover b v x = i := congrArg (fun z : Row => z.2.1) new
  rw [eq]
  exact ⟨inside.1,new⟩

private theorem permutation_eq {n : ℕ} (r : Fin n ≃ Fin n) (f : Fin n → ℕ)
    (small : ∀ x, f x ≤ (r x).val) (inj : Function.Injective f) (x : Fin n) :
    f x = (r x).val := by
  let g := fun i => (⟨f i,(small i).trans_lt (r i).isLt⟩ : Fin n)
  have one : Function.Injective g := fun _ _ eq => inj (congrArg Fin.val eq)
  let l := Equiv.ofBijective g (Finite.injective_iff_bijective.mp one)
  have total : ∑ i, f i = ∑ i, (r i).val :=
    (l.sum_comp Fin.val).trans (r.sum_comp Fin.val).symm
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => small i)).mp total x (Finset.mem_univ _)

theorem Entering.transported (e : Entering p v) (hs : UMP.Independent G.matrix s)
    (q : Chart G s b) (order : Sorted n b high) (x : Fin n) :
    recover b v x = (q.rank x).val := by
  have le := e.bound hs q order
  refine permutation_eq q.rank (recover b v) (fun i => (le i).1) ?_ x
  intro i j eq
  apply e.inj
  have row_j := (le j).2
  rw [← eq] at row_j
  exact order.distinct _ ((le i).1.trans_lt (q.rank i).isLt) _ _ (le i).2 row_j

end GMP.Terrain
