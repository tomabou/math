import GMP.Tree.Colors

/-!
# Names of the rows produced when a vertex is finished

Each discovered vertex owns exactly one row. A component root writes
to its own artificial position. A child writes to the position of the
input edge that discovered it.
-/

namespace GMP.Tree

open Finset Greedy

abbrev Edge (m : ℕ) := Fin m × Bool

variable {n m : ℕ} {e f : Edge m} {u v x y : Fin n}

theorem input_ne_root (e : Edge m) (x : Fin n) : inputId e ≠ rootId m x :=
  (lt_of_le_of_lt (inputId_bounds e).2 (rootId_bounds m x).1).ne

theorem root_injective (m : ℕ) : Function.Injective (@rootId n m) := by
  intro x y eq
  simp [rootId,Fin.ext_iff] at *
  exact eq

structure Tickets (X : Finset (Fin n)) (D : Finset (Edge m)) (c : Color n)
    (k : Fin n → ℕ) : Prop where
  root : ∀ x ∈ X, c x = x → k x = rootId m x
  child : ∀ x ∈ X, c x ≠ x → ∃ e ∈ D, k x = inputId e
  hit : ∀ e ∈ D, ∃ x ∈ X, k x = inputId e
  inj : ∀ x ∈ X, ∀ y ∈ X, k x = k y → x = y

namespace Tickets

variable {X : Finset (Fin n)} {D : Finset (Edge m)} {c : Color n} {k : Fin n → ℕ}

theorem empty (n m : ℕ) :
    Tickets (∅ : Finset (Fin n)) (∅ : Finset (Edge m)) id (fun _ => 0) := by
  constructor <;> simp

theorem lookup_root (h : Tickets X D c k) (hx : x ∈ X) (eq : k x = rootId m v) :
    c x = x ∧ x = v := by
  by_cases root : c x = x
  · exact ⟨root,root_injective m ((h.root _ hx root).symm.trans eq)⟩
  obtain ⟨e,_,he⟩ := h.child _ hx root
  exact (input_ne_root e v (he.symm.trans eq)).elim

theorem lookup_input (h : Tickets X D c k) (hx : x ∈ X) (eq : k x = inputId e) :
    c x ≠ x ∧ e ∈ D := by
  have child : c x ≠ x := fun root =>
    input_ne_root e x (eq.symm.trans (h.root _ hx root))
  obtain ⟨f,hf,hit⟩ := h.child _ hx child
  have id := inputId_injective (hit.symm.trans eq)
  exact ⟨child,id ▸ hf⟩

theorem bounds (h : Tickets X D c k) (hx : x ∈ X) : 1 ≤ k x ∧ k x ≤ 2*m+n := by
  by_cases root : c x = x
  · rw [h.root _ hx root]
    have := rootId_bounds m x
    omega
  obtain ⟨e,_,eq⟩ := h.child _ hx root
  rw [eq]
  have := inputId_bounds e
  omega

theorem register (h : Tickets X D c k) {d : Color n} {D' : Finset (Edge m)} {j : ℕ}
    (fresh : v ∉ X) (same : ∀ x ∈ X, d x = c x) (more : D ⊆ D')
    (rt : d v = v → j = rootId m v) (ch : d v ≠ v → ∃ e ∈ D', j = inputId e)
    (new : ∀ e ∈ D', e ∉ D → j = inputId e) (free : ∀ x ∈ X, k x ≠ j) :
    Tickets (insert v X) D' d (Function.update k v j) := by
  let k' := Function.update k v j
  have old (x) (hx : x ∈ X) : k' x = k x :=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
  have atV : k' v = j := by simp [k']
  change Tickets (insert v X) D' d k'
  constructor
  · intro x hx root
    rcases mem_insert.mp hx with rfl|mem
    · exact atV.trans (rt root)
    rw [same x mem] at root
    exact (old x mem).trans (h.root _ mem root)
  · intro x hx child
    rcases mem_insert.mp hx with rfl|mem
    · rw [atV]
      exact ch child
    rw [same x mem] at child
    obtain ⟨e,he,eq⟩ := h.child _ mem child
    exact ⟨e,more he,(old x mem).trans eq⟩
  · intro e he
    by_cases pre : e ∈ D
    · obtain ⟨x,hx,eq⟩ := h.hit e pre
      exact ⟨x,mem_insert_of_mem hx,(old _ hx).trans eq⟩
    exact ⟨v,mem_insert_self _ _,atV.trans (new _ he pre)⟩
  · intro x hx y hy eq
    rcases mem_insert.mp hx with eqx|hx' <;> rcases mem_insert.mp hy with eqy|hy'
    · exact eqx.trans eqy.symm
    · rw [eqx,atV,old _ hy'] at eq
      exact (free _ hy' eq.symm).elim
    · rw [eqy,atV,old _ hx'] at eq
      exact (free _ hx' eq).elim
    rw [old _ hx',old _ hy'] at eq
    exact h.inj _ hx' _ hy' eq

theorem new_root (h : Tickets X D c k) (fresh : v ∉ X) (self : c v = v) :
    Tickets (insert v X) D c (Function.update k v (rootId m v)) := by
  refine h.register fresh (fun _ _ => rfl) (Subset.refl _) (fun _ => rfl)
    (fun ne => (ne self).elim) (fun _ mem ne => (ne mem).elim) ?_
  intro x hx eq
  exact fresh ((h.lookup_root hx eq).2 ▸ hx)

theorem new_child (h : Tickets X D c k) (fresh : v ∉ X) (distinct : u ≠ v)
    (unused : e ∉ D) :
    Tickets (insert v X) (insert e D) (Function.update c v u)
      (Function.update k v (inputId e)) := by
  have diff : Function.update c v u v ≠ v := by simpa
  refine h.register fresh
    (fun _ hx => Function.update_of_ne (by rintro rfl; contradiction) _ _)
    (subset_insert _ _) (fun eq => (diff eq).elim) (fun _ => ⟨e,mem_insert_self _ _,rfl⟩)
    ?_ (fun _ hx eq => unused (h.lookup_input hx eq).2)
  intro f hf pre
  rw [(mem_insert.mp hf).resolve_right pre]

end Tickets
end GMP.Tree
