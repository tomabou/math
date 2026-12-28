import GMP.Tree.Tickets

/-!
# A partial spanning forest and its fundamental cuts

Opening a vertex on a new edge creates a singleton subtree. Both
endpoints of the new edge lie on the same side of every earlier cut,
since a new vertex belongs exactly to the open intervals containing
the stack head. Closing a vertex changes no cut on discovered vertices.
-/

namespace GMP.Tree

open Finset Greedy

structure Stage (n m : ℕ) where
  t : Tour n
  c : Color n
  k : Fin n → ℕ
  D : Finset (Edge m)

variable {n m : ℕ} {w : Stage n m} {G : Instance (Fin n) (Fin m)}
  {S : Finset (Edge m)} {e f : Edge m} {u v x : Fin n} {l : List (Fin n)}

def touches (G : Instance (Fin n) (Fin m)) (e : Edge m) (u v : Fin n) :=
  Direction u v (G.edge e).1 (G.edge e).2

theorem touches.rev (d : touches G e u v) : touches G e v u := Or.symm d

theorem touches.both {P : Fin n → Prop} (d : touches G e u v) :
    P (G.edge e).1 ∧ P (G.edge e).2 ↔ P u ∧ P v := by
  rcases d with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  exact and_comm

def splits (G : Instance (Fin n) (Fin m)) (t : Tour n) (x : Fin n) (e : Edge m) :=
  ¬ (t.Below x (G.edge e).1 ↔ t.Below x (G.edge e).2)

theorem touches.split {t : Tour n} (d : touches G e u v) :
    splits G t x e ↔ ¬ (t.Below x u ↔ t.Below x v) := by
  unfold splits
  rcases d with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  exact not_congr iff_comm

namespace Stage

def empty (n m : ℕ) : Stage n m := ⟨Tour.empty n,id,fun _ => 0,∅⟩

def root (w : Stage n m) (v : Fin n) : Stage n m :=
  ⟨w.t.enter v,w.c,Function.update w.k v (rootId m v),w.D⟩

def child (w : Stage n m) (u v : Fin n) (e : Edge m) : Stage n m :=
  ⟨w.t.enter v,Function.update w.c v (w.c u),Function.update w.k v (inputId e),insert e w.D⟩

def leave (w : Stage n m) (v : Fin n) (l : List (Fin n)) : Stage n m :=
  ⟨w.t.leave v l,w.c,w.k,w.D⟩

structure Sound (G : Instance (Fin n) (Fin m)) (S : Finset (Edge m)) (w : Stage n m) : Prop where
  ord : w.t.Ordered
  colors : Colors w.t w.c
  tickets : Tickets w.t.seen w.D w.c w.k
  components : Components G w.D w.c
  subset : w.D ⊆ S
  ends : ∀ e ∈ w.D, (G.edge e).1 ∈ w.t.seen ∧ (G.edge e).2 ∈ w.t.seen
  cut : ∀ x ∈ w.t.seen, ∀ e ∈ w.D, splits G w.t x e ↔ w.k x = inputId e

theorem sound_empty (G : Instance (Fin n) (Fin m)) (S : Finset (Edge m)) :
    Sound G S (empty n m) :=
  ⟨Tour.empty_ordered n,Colors.empty n,Tickets.empty n m,Components.empty G,
   empty_subset _,by simp [empty],by simp [empty,Tour.empty]⟩

namespace Sound

theorem unchanged (h : Sound G S w) (fresh : v ∉ w.t.seen) (hx : x ∈ w.t.seen)
    (he : e ∈ w.D) : splits G (w.t.enter v) x e ↔ w.k x = inputId e := by
  rw [← h.cut x hx e he]
  unfold splits
  rw [Tour.below_enter fresh hx (h.ends _ he).1,Tour.below_enter fresh hx (h.ends _ he).2]

theorem new_singleton (h : Sound G S w) (fresh : v ∉ w.t.seen)
    (he : e ∈ w.D) : ¬ splits G (w.t.enter v) v e := by
  have left := h.ord.new_below fresh (h.ends _ he).1
  have right := h.ord.new_below fresh (h.ends _ he).2
  simp [splits,left,right]

theorem root (h : Sound G S w) (nil : w.t.stack = []) (fresh : v ∉ w.t.seen) :
    Sound G S (w.root v) := by
  refine ⟨h.ord.enter fresh,h.colors.root h.ord nil fresh,
    h.tickets.new_root fresh (h.colors.unused _ fresh),h.components,h.subset,?_,?_⟩
  · intro f hf
    exact ⟨mem_insert_of_mem (h.ends _ hf).1,mem_insert_of_mem (h.ends _ hf).2⟩
  · intro x hx f hf
    change splits G (w.t.enter v) x f ↔ Function.update w.k v (rootId m v) x = inputId f
    rcases mem_insert.mp hx with eq|old
    · rw [eq,Function.update_self]
      exact iff_of_false (h.new_singleton fresh hf) (input_ne_root f v).symm
    rw [Function.update_of_ne (Tour.old_ne fresh old)]
    exact h.unchanged fresh old hf

theorem child (h : Sound G S w) (head : w.t.stack = u :: l) (fresh : v ∉ w.t.seen)
    (le : v ≤ w.c u) (he : e ∈ S) (d : touches G e u v) :
    Sound G S (w.child u v e) := by
  have base := h.ord.seen u (by simp [head])
  have unused : e ∉ w.D := by
    intro mem
    exact fresh ((d.both (P := fun x => x ∈ w.t.seen)).mp (h.ends _ mem)).2
  have ne := Tour.old_ne fresh (h.colors.known _ base)
  refine ⟨h.ord.enter fresh,h.colors.child h.ord head fresh le,
    h.tickets.new_child fresh ne unused,?_,insert_subset he h.subset,?_,?_⟩
  · change Components G (insert e w.D) (Function.update w.c v (w.c u))
    rw [← h.colors.redirect_eq fresh]
    apply h.components.after
    rcases d with ⟨l,r⟩|⟨l,r⟩ <;> simp [Direction,l,r,h.colors.unused _ fresh]
  · intro f hf
    rcases mem_insert.mp hf with eq|old
    · rw [eq]
      exact (d.both (P := fun x => x ∈ insert v w.t.seen)).mpr
        ⟨mem_insert_of_mem base,mem_insert_self _ _⟩
    exact ⟨mem_insert_of_mem (h.ends _ old).1,mem_insert_of_mem (h.ends _ old).2⟩
  · intro x hx f hf
    change splits G (w.t.enter v) x f ↔ Function.update w.k v (inputId e) x = inputId f
    rcases mem_insert.mp hx with eqx|hx' <;> rcases mem_insert.mp hf with eqf|hf'
    · rw [eqx,eqf,Function.update_self,d.split]
      exact iff_of_true (fun p => h.ord.new_below fresh base (p.mpr (Tour.enter_self _ _))) rfl
    · rw [eqx,Function.update_self]
      exact iff_of_false (h.new_singleton fresh hf')
        (fun eq => unused (inputId_injective eq ▸ hf'))
    · rw [eqf,Function.update_of_ne (Tour.old_ne fresh hx'),d.split,
        Tour.below_enter fresh hx' base,h.ord.below_new fresh hx',h.ord.top head hx']
      exact iff_of_false (fun p => p Iff.rfl)
        (fun eq => unused (h.tickets.lookup_input hx' eq).2)
    rw [Function.update_of_ne (Tour.old_ne fresh hx')]
    exact h.unchanged fresh hx' hf'

theorem leave (h : Sound G S w) (head : w.t.stack = v :: l) :
    Sound G S (w.leave v l) := by
  refine ⟨h.ord.leave head,h.colors.leave h.ord head,h.tickets,h.components,h.subset,h.ends,?_⟩
  intro x hx e he
  change splits G (w.t.leave v l) x e ↔ w.k x = inputId e
  rw [← h.cut x hx e he]
  unfold splits
  rw [h.ord.below_leave head (h.ends _ he).1,h.ord.below_leave head (h.ends _ he).2]

end Sound
end Stage
end GMP.Tree
