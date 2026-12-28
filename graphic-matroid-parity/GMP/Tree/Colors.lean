import GMP.Tree.Tour

/-!
# Components discovered by the traversal

Unseen vertices still represent themselves. In the current depth-first
stack, every vertex has the same representative. Discovery of a child
redirects just one vertex, which also realizes a merge of components.
-/

namespace GMP.Tree

open Finset Greedy

structure Colors {n : ℕ} (t : Tour n) (c : Color n) : Prop where
  unused : ∀ x ∉ t.seen, c x = x
  known : ∀ x ∈ t.seen, c x ∈ t.seen
  fixed : ∀ x, c (c x) = c x
  maximal : ∀ x, x ≤ c x
  same : ∀ x ∈ t.seen, ∀ y ∈ t.seen, t.Below x y → c x = c y
  covers : ∀ x ∈ t.seen, t.Below (c x) x

namespace Colors

variable {n : ℕ} {t : Tour n} {c : Color n}
  {u v x y : Fin n} {l : List (Fin n)}

theorem empty (n : ℕ) : Colors (Tour.empty n) id := by
  constructor <;> simp [Tour.empty]

theorem root_mem (h : Colors t c) (rx : c x = x) (hx : x ∈ t.seen)
    (hy : y ∈ t.seen) : t.Below x y ↔ c y = x := by
  constructor
  · intro under
    exact (h.same _ hx _ hy under).symm.trans rx
  · intro eq
    exact eq ▸ h.covers _ hy

theorem excludes (h : Colors t c) (ord : t.Ordered) (nx : c x ≠ x) (hx : x ∈ t.seen)
    (hy : y ∈ t.seen) (ry : c y = y) : ¬ t.Below x y := by
  intro under
  have eq := (h.same x hx y hy under).trans ry
  have rev : t.Below y x := eq ▸ h.covers _ hx
  exact nx (eq.trans (ord.antisymm hx hy under rev).symm)

theorem active (h : Colors t c) (ord : t.Ordered) (hu : u ∈ t.stack) :
    c u ∈ t.stack := by
  have su := ord.seen u hu
  exact ((ord.active (h.known _ su) hu).mp (h.covers _ su)).1

theorem together (h : Colors t c) (ord : t.Ordered) (head : t.stack = u :: l)
    (hx : x ∈ t.stack) : c x = c u :=
  h.same x (ord.seen _ hx) u (ord.seen _ (by simp [head]))
    ((ord.top head (ord.seen _ hx)).mpr hx)

theorem redirect_eq (h : Colors t c) (fresh : v ∉ t.seen) (r : Fin n) :
    merge c v r = Function.update c v r := by
  funext x
  by_cases eq : x = v
  · simp [merge,redirect,eq,h.unused _ fresh]
  have ne : c x ≠ v := by
    by_cases hx : x ∈ t.seen
    · exact Tour.old_ne fresh (h.known _ hx)
    rwa [h.unused _ hx]
  simp [merge,redirect,ne,eq]

theorem root (h : Colors t c) (ord : t.Ordered) (nil : t.stack = [])
    (fresh : v ∉ t.seen) : Colors (t.enter v) c := by
  have self := h.unused _ fresh
  refine ⟨fun x hx => h.unused _ (fun mem => hx (mem_insert_of_mem mem)),
    ?_,h.fixed,h.maximal,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with eq|old
    · rw [eq,self]
      exact mem_insert_self _ _
    exact mem_insert_of_mem (h.known _ old)
  · intro x hx y hy below
    rcases mem_insert.mp hx with eqx|oldx <;> rcases mem_insert.mp hy with eqy|oldy
    · rw [eqx,eqy]
    · rw [eqx] at below
      exact (ord.new_below fresh oldy below).elim
    · rw [eqy] at below
      have act := (ord.below_new fresh oldx).mp below
      simp [nil] at act
    exact h.same _ oldx _ oldy ((Tour.below_enter fresh oldx oldy).mp below)
  · intro x hx
    rcases mem_insert.mp hx with eqx|oldx
    · rw [eqx,self]
      exact Tour.enter_self _ _
    exact (Tour.below_enter fresh (h.known _ oldx) oldx).mpr (h.covers _ oldx)

theorem child (h : Colors t c) (ord : t.Ordered) (head : t.stack = u :: l)
    (fresh : v ∉ t.seen) (le : v ≤ c u) :
    Colors (t.enter v) (Function.update c v (c u)) := by
  let d := Function.update c v (c u)
  have mem : u ∈ t.stack := by simp [head]
  have su := ord.seen _ mem
  have old (x) (hx : x ∈ t.seen) : d x = c x :=
    Function.update_of_ne (Tour.old_ne fresh hx) _ _
  have new : d v = c u := by simp [d]
  change Colors (t.enter v) d
  constructor
  · intro x hx
    have ne : x ≠ v := fun eq => hx (eq ▸ mem_insert_self _ _)
    exact (Function.update_of_ne ne _ _).trans
      (h.unused _ (fun m => hx (mem_insert_of_mem m)))
  · intro x hx
    rcases mem_insert.mp hx with eqx|oldx
    · rw [eqx,new]
      exact mem_insert_of_mem (h.known _ su)
    rw [old _ oldx]
    exact mem_insert_of_mem (h.known _ oldx)
  · intro x
    by_cases eq : x = v
    · rw [eq,new,old _ (h.known _ su),h.fixed]
    by_cases hx : x ∈ t.seen
    · rw [old _ hx,old _ (h.known _ hx),h.fixed]
    have dx : d x = x := (Function.update_of_ne eq _ _).trans (h.unused _ hx)
    rw [dx,dx]
  · intro x
    by_cases eq : x = v
    · rwa [eq,new]
    simpa only [d,Function.update_of_ne eq] using h.maximal x
  · intro x hx y hy under
    rcases mem_insert.mp hx with eqx|oldx <;> rcases mem_insert.mp hy with eqy|oldy
    · rw [eqx,eqy]
    · rw [eqx] at under
      exact (ord.new_below fresh oldy under).elim
    · rw [eqy] at under ⊢
      rw [new,old _ oldx]
      exact h.together ord head ((ord.below_new fresh oldx).mp under)
    rw [old _ oldx,old _ oldy]
    exact h.same _ oldx _ oldy ((Tour.below_enter fresh oldx oldy).mp under)
  · intro x hx
    rcases mem_insert.mp hx with eqx|oldx
    · rw [eqx,new]
      exact (ord.below_new fresh (h.known _ su)).mpr (h.active ord mem)
    rw [old _ oldx]
    exact (Tour.below_enter fresh (h.known _ oldx) oldx).mpr (h.covers _ oldx)

theorem leave (h : Colors t c) (ord : t.Ordered) (head : t.stack = v :: l) :
    Colors (t.leave v l) c :=
  ⟨h.unused,h.known,h.fixed,h.maximal,
   fun _ hx _ hy under => h.same _ hx _ hy ((ord.below_leave head hy).mp under),
   fun _ hx => (ord.below_leave head hx).mpr (h.covers _ hx)⟩

end Colors
end GMP.Tree
