import FastLDMI.Window.Roster

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {P d e : Finset V} {b u v : V ⊕ V → K}

namespace Roster
variable {R : Roster V K} {a : Option V} {n : ℕ}
  (p : R.Ready D)

theorem within.subset (q : R.within D i d) : d ⊆ R.grant i := by
  intro j h
  exact q (inr j) (by simp [twins,h])

theorem earlier.extend (m : R.earlier D d n) (h : R.active i) (l : n ≤ R.stamp i)
    (q : R.within D i e) : R.earlier D (d ∪ e) (R.stamp i) := by
  intro t y
  rw [double_union,mem_union] at y
  rcases y with z|z
  · obtain ⟨j,hj,b,f⟩ := m _ z
    exact ⟨j,hj,b.trans l,f⟩
  exact ⟨i,h,le_rfl,q _ z⟩

theorem cold.plus (a : R.cold D u) (b : R.cold D v) : R.cold D (u+v) := by
  intro j; rw [dotProduct_add,a j,b j,add_zero]

namespace Ready
include p

omit [DecidableEq V] in
theorem old (h : R.active i) (m : R.within D i d)
    (u : V ⊕ V → K) (t : Supp (twins d) u) (z : place D (R.read i) ⬝ᵥ u = 0) :
    R.cold D u := by
  intro j
  by_cases n : j = i
  · exact n.symm ▸ z
  exact dot_blank _ _ t fun a e => p.assigned i h _ (m a e) _ n

omit [DecidableEq V] in
theorem later (r : R.earlier D d n) (w : Supp (twins d) u)
    (z : R.active j → R.stamp j ≤ n → False) : place D (R.read j) ⬝ᵥ u = 0 := by
  apply dot_blank _ _ w
  intro t y
  obtain ⟨a,h,b,f⟩ := r _ y
  exact p.assigned a h _ f _ fun e => by subst j; exact z h b

omit [DecidableEq V] in
theorem earlier_out (m : R.earlier D e n) (q : R.before i n)
    (t : V ⊕ V) (z : t ∈ twins e) : R.root (pointer D.hub t) ≠ R.root i := by
  obtain ⟨j,h,b,f⟩ := m _ z
  rw [p.locality j h _ f]
  exact fun e => (q _ h e).not_ge b

end Ready

end Roster

end
end FastLDMI.Gliding
