import GMP.Tour.Setup

/-!
# Every incidence basis gives the spanning certificate

The root vertex is assigned the zero vector. The coordinate of a tree
edge is a linear functional; its nonzero vertex values form exactly the
required shore. This argument applies to any intermediate basis, even
if the completion forest is no longer the canonical one.
-/

namespace GMP.Tour

open Module GMP.Queries.Digit

def vertex (n t : ℕ) : Greedy.Vector n :=
  if h : t < n then Greedy.point ⟨t,h⟩ else 0

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}

def column (G : Instance (Fin n) (Fin m)) (e : ℕ) :=
  vertex n (home G (arc (n+1) e false)) - vertex n (home G (arc (n+1) e true))

@[simp] theorem vertex_named (v : Fin n) : vertex n v.val = Greedy.point v := by simp [vertex]

@[simp] theorem vertex_marker (n : ℕ) : vertex n n = 0 := by simp [vertex]

theorem column_input (G : Instance (Fin n) (Fin m)) (e : Tree.Edge m) :
    column G (Tree.slot e) = G.incidence e := by
  rw [column,(home_input G e).1,(home_input G e).2,vertex_named,vertex_named,Greedy.incidence_diff]
  rfl

theorem column_completion (G : Instance (Fin n) (Fin m)) (v : Fin n) :
    column G (rootSlot m v) = Pi.single v 1 := by
  rw [column,(home_completion G v).1,(home_completion G v).2,vertex_named,vertex_marker,sub_zero]
  ext i
  simp [Greedy.point,Pi.single_apply,eq_comm]

theorem home_bound (G : Instance (Fin n) (Fin m)) (i : ℕ) (hi : i < 2*m+n) (b : Bool) :
    home G (arc (n+1) i b) < n+1 := by
  rcases edge_cases hi with ⟨e,rfl⟩|⟨v,rfl⟩
  · cases b <;> simp [(home_input G e).1,(home_input G e).2]
  cases b <;> simp [(home_completion G v).1,(home_completion G v).2]

def shore (f : Greedy.Vector n →ₗ[Bit] Bit) (x : ℕ) := f (vertex n x) ≠ 0

theorem different (f : Greedy.Vector n →ₗ[Bit] Bit) (x y : ℕ) :
    (¬ (shore f x ↔ shore f y)) ↔ f (vertex n x - vertex n y) ≠ 0 := by
  rw [map_sub]
  exact (by decide : ∀ a b : Bit, (¬ (a ≠ 0 ↔ b ≠ 0)) ↔ a-b ≠ 0) _ _

theorem shore_of_predicate (n : ℕ) (P : ℕ → Prop) :
    ∃ f : Greedy.Vector n →ₗ[Bit] Bit,
      ∀ v < n+1, shore f v ↔ ¬ (P v ↔ P n) := by
  classical
  let f : Greedy.Vector n →ₗ[Bit] Bit :=
    ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => ¬ (P i.val ↔ P n)), LinearMap.proj i
  refine ⟨f,?_⟩
  intro v hv
  rcases (Nat.lt_succ_iff.mp hv).eq_or_lt with rfl|lt
  · simp [shore]
  let x : Fin n := ⟨v,lt⟩
  change shore f x.val ↔ ¬ (P x.val ↔ P n)
  simp [shore,vertex_named,f,LinearMap.sum_apply,Greedy.point]

structure Dictionary {I : Type} (G : Instance (Fin n) (Fin m)) (onTree : ℕ → Bool)
    (name : I → ℕ) (B : Basis I Bit (Greedy.Vector n)) : Prop where
  bound : ∀ i, name i < 2*m+n
  active : ∀ i, onTree (name i) = true
  unique : Function.Injective name
  onto : ∀ e < 2*m+n, onTree e = true → ∃ i, name i = e
  entry : ∀ i, B i = column G (name i)

namespace Dictionary

variable {I : Type} {name : I → ℕ} {onTree : ℕ → Bool}
    {B : Basis I Bit (Greedy.Vector n)} {rot rank : ℕ → ℕ}

theorem cut (h : Dictionary G onTree name B) (i : I) :
    Cut (n+1) (2*m+n) (home G) onTree (name i) (shore (B.coord i)) := by
  classical
  intro e he live
  obtain ⟨j,rfl⟩ := h.onto _ he live
  rw [different,← column,← h.entry,Basis.coord_apply,Basis.repr_self_apply,h.unique.eq_iff]
  simp

theorem spanning (h : Dictionary G onTree name B) :
    Spanning (n+1) (2*m+n) (home G) onTree := by
  refine ⟨Nat.zero_lt_succ _,fun _ hv => ite_eq_left hv,home_bound G,?_,?_⟩
  · intro e he live
    obtain ⟨i,rfl⟩ := h.onto e he live
    exact ⟨_,h.cut i⟩
  intro P along
  obtain ⟨f,rep⟩ := shore_of_predicate n P
  have zero : f = 0 := by
    apply B.ext
    intro i
    rw [LinearMap.zero_apply,h.entry,column]
    by_contra ne
    have opposite := (different _ _ _).mpr ne
    rw [rep _ (home_bound G _ (h.bound _) false),rep _ (home_bound G _ (h.bound _) true),
      along _ (h.bound i) (h.active i)] at opposite
    exact opposite Iff.rfl
  have same (v : ℕ) (hv : v < n+1) : P v ↔ P n := by
    have not := rep v hv
    rw [zero,shore,LinearMap.zero_apply] at not
    exact not_not.mp fun bad => (not.mpr bad) rfl
  exact fun u hu v hv => ((same u hu).trans (same v hv).symm).mp

theorem coordinate (h : Dictionary G onTree name B) (o : Realizes G onTree rot rank)
    (i : I) {u v : ℕ} (hu : u < room n m) (hv : v < room n m) :
    coord rank (arc (n+1) (name i) false) (arc (n+1) (name i) true) u v =
      B.coord i (vertex n (home G u)-vertex n (home G v)) := by
  have test := (o.coordinate (h.bound i) (h.active i) (h.cut i) hu hv).trans (different _ _ _)
  exact (by decide : ∀ a b : Bit, (a ≠ 0 ↔ b ≠ 0) → a = b) _ _ test

theorem matrix (h : Dictionary G onTree name B) (o : Realizes G onTree rot rank)
    (i : I) (j : ℕ) (hj : j < 2*m+n) :
    coord rank (arc (n+1) (name i) false) (arc (n+1) (name i) true)
      (arc (n+1) j false) (arc (n+1) j true) = B.coord i (column G j) :=
  h.coordinate o i (arc_lt _ hj false) (arc_lt _ hj true)

end Dictionary
end GMP.Tour
