import GMP.Tree.Stage

/-!
# Adjacency lists and directed incidence scans

Both orientations of every selected edge are initially present. A
directed entry may be removed exactly when its endpoints have been
visited in the same component. This invariant also covers reverse
entries and parallel edges without reasoning about unique paths.
-/

namespace GMP.Tree

open Finset

abbrev Entries (n m : ℕ) := List (Fin n × Edge m)
abbrev Inbox (n m : ℕ) := Fin n → Entries n m

variable {n m : ℕ} {w : Stage n m} {G : Instance (Fin n) (Fin m)}
  {S : Finset (Edge m)} {e f : Edge m} {u v x y : Fin n} {l : List (Fin n)}
  {q : Inbox n m} {r : Entries n m}

namespace Inbox

def empty (n m : ℕ) : Inbox n m := fun _ => []

def push (q : Inbox n m) (u v : Fin n) (e : Edge m) : Inbox n m :=
  Function.update q u ((v,e) :: q u)

def both (G : Instance (Fin n) (Fin m)) (q : Inbox n m) (e : Edge m) : Inbox n m :=
  let u := (G.edge e).1
  let v := (G.edge e).2
  push (push q u v e) v u e

def size (q : Inbox n m) := ∑ x, (q x).length

@[simp] theorem size_empty (n m : ℕ) : size (empty n m) = 0 := by simp [empty,size]

theorem size_push (q : Inbox n m) (u v : Fin n) (e : Edge m) :
    size (push q u v e) = size q + 1 := by
  have eq (x) : (push q u v e x).length = (q x).length + (if x = u then 1 else 0) := by
    by_cases h : x = u <;> simp [push,h]
  simp [size,eq,sum_add_distrib]

theorem size_both (G : Instance (Fin n) (Fin m)) (q : Inbox n m) (e : Edge m) :
    size (both G q e) = size q + 2 := by simp [both,size_push]

theorem size_pop (h : q u = (v,e)::r) : size q = size (Function.update q u r) + 1 := by
  have eq : push (Function.update q u r) u v e = q := by
    funext x
    by_cases hx : x = u <;> simp [push,h,hx]
  exact (congrArg size eq).symm.trans (size_push _ _ _ _)

theorem mem_push :
    (y,f) ∈ push q u v e x ↔ (x = u ∧ y = v ∧ f = e) ∨ (y,f) ∈ q x := by
  by_cases hx : x = u <;> simp [push,hx]

theorem mem_both :
    (y,f) ∈ both G q e x ↔ (f = e ∧ touches G e x y) ∨ (y,f) ∈ q x := by
  rw [both]
  simp only [mem_push,touches,Greedy.Direction]
  grind

structure Offers (G : Instance (Fin n) (Fin m)) (S : Finset (Edge m)) (q : Inbox n m) : Prop where
  mem : ∀ x y f, (y,f) ∈ q x ↔ f ∈ S ∧ touches G f x y

theorem offers_empty (G : Instance (Fin n) (Fin m)) :
    Offers G ∅ (empty n m) := ⟨by simp [empty]⟩

theorem Offers.add (h : Offers G S q) (e : Edge m) :
    Offers G (insert e S) (both G q e) := by
  constructor
  intro x y f
  rw [mem_both,h.mem,mem_insert]
  by_cases eq : f = e
  · simp [eq]
  simp [eq]

end Inbox

structure Delivery (G : Instance (Fin n) (Fin m)) (S : Finset (Edge m)) (w : Stage n m)
    (q : Inbox n m) : Prop where
  valid : ∀ u v e, (v,e) ∈ q u → e ∈ S ∧ touches G e u v
  sent : ∀ e ∈ S, ∀ u v, touches G e u v → (v,e) ∉ q u →
    u ∈ w.t.seen ∧ v ∈ w.t.seen ∧ w.c u = w.c v
  done : ∀ u, w.t.Done u → q u = []

namespace Delivery

theorem init (h : Inbox.Offers G S q) : Delivery G S (Stage.empty n m) q :=
  ⟨fun u v e => (h.mem u v e).mp,fun _ he _ _ d miss =>
    (miss ((h.mem ..).mpr ⟨he,d⟩)).elim,by simp [Stage.empty,Tour.Done,Tour.empty]⟩

theorem pop (h : Delivery G S w q) (su : u ∈ w.t.seen) (sv : v ∈ w.t.seen)
    (same : w.c u = w.c v) (top : q u = (v,e)::r) :
    Delivery G S w (Function.update q u r) := by
  constructor
  · intro x y f mem
    apply h.valid
    by_cases eq : x = u
    · subst x
      rw [top]
      exact List.mem_cons_of_mem _ (by simpa using mem)
    simpa [eq] using mem
  · intro f hf x y d miss
    by_cases eq : x = u
    · subst x
      by_cases pair : (y,f) = (v,e)
      · have ey : y = v := congrArg Prod.fst pair
        rw [ey]
        exact ⟨su,sv,same⟩
      apply h.sent _ hf _ _ d
      simpa [top,pair] using miss
    exact h.sent _ hf _ _ d (by simpa [eq] using miss)
  · intro x hx
    have ne : x ≠ u := by
      intro eq
      have nil := h.done _ hx
      simp [eq,top] at nil
    rw [Function.update_of_ne ne,h.done _ hx]

theorem root (h : Delivery G S w q) (fresh : v ∉ w.t.seen) :
    Delivery G S (w.root v) q := by
  refine ⟨h.valid,?_,fun x hx => h.done _ ((Tour.done_enter fresh).mp hx)⟩
  intro e he x y d miss
  obtain ⟨sx,sy,same⟩ := h.sent _ he _ _ d miss
  exact ⟨mem_insert_of_mem sx,mem_insert_of_mem sy,same⟩

theorem child (h : Delivery G S w q) (fresh : v ∉ w.t.seen) (u : Fin n) (e : Edge m) :
    Delivery G S (w.child u v e) q := by
  refine ⟨h.valid,?_,fun _ hx => h.done _ ((Tour.done_enter fresh).mp hx)⟩
  intro f hf x y d miss
  obtain ⟨sx,sy,same⟩ := h.sent _ hf _ _ d miss
  exact ⟨mem_insert_of_mem sx,mem_insert_of_mem sy,by
    simp [Stage.child,Tour.old_ne fresh sx,Tour.old_ne fresh sy,same]⟩

theorem leave (h : Delivery G S w q) (ord : w.t.Ordered) (head : w.t.stack = v :: l)
    (nil : q v = []) : Delivery G S (w.leave v l) q := by
  refine ⟨h.valid,h.sent,?_⟩
  intro x hx
  rcases (ord.done_leave head).mp hx with rfl|old
  · exact nil
  exact h.done _ old

theorem seen_same (h : Delivery G S w q) (ord : w.t.Ordered) (colors : Colors w.t w.c)
    (head : w.t.stack = u :: l) (mem : (v,e) ∈ q u) (sv : v ∈ w.t.seen) :
    w.c u = w.c v := by
  by_cases live : v ∈ w.t.stack
  · exact (colors.together ord head live).symm
  have nil := h.done _ ⟨sv,live⟩
  obtain ⟨he,d⟩ := h.valid _ _ _ mem
  exact (h.sent _ he _ _ d.rev (by simp [nil])).2.2.symm

/-- A selected edge omitted by the traversal would have both endpoints
in the same component of a proper subforest. Its incidence column would
already be spanned, contradicting independence. -/
theorem complete (h : Delivery G S w q) (good : w.Sound G S) (forest : G.Forest S)
    (all : ∀ x, w.t.Done x) : w.D = S := by
  refine Subset.antisymm good.subset ?_
  intro e he
  by_contra missing
  have d : touches G e (G.edge e).1 (G.edge e).2 := Or.inl ⟨rfl,rfl⟩
  have same := (h.sent _ he _ _ d (by simp [h.done _ (all _)])).2.2
  have sub := insert_subset he good.subset
  have ok : G.Forest (insert e w.D) := fun T ht => forest T (Subset.trans ht sub)
  exact ((good.components.insert_iff missing).mp ok).2 same

end Delivery
end GMP.Tree
