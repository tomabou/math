import GMP.Tree.Tickets

/-!
# Parent pointers and closing rows

A vertex cell stores its entry rank, the previous stack head and its
write address. The unused rank `n` marks an undiscovered vertex. When
a vertex leaves the stack its row is written once, and remains unchanged
until the last scan of nonforest positions.
-/

namespace GMP.Tree

open Finset

abbrev Node := ℕ × ℕ × ℕ

variable {n m : ℕ} {t : Tour n} {v x : Fin n} {l : List (Fin n)}
  {k : Fin n → ℕ} {a : Array Node} {z : Array Row}

def tip (l : List (Fin n)) := l.head?.elim n Fin.val

@[simp] theorem tip_nil (n : ℕ) : tip ([] : List (Fin n)) = n := rfl
@[simp] theorem tip_cons (v : Fin n) (l : List (Fin n)) : tip (v::l) = v.val := rfl

def unseen (n : ℕ) : Node := (n,n,0)
def node (a : Array Node) (x : Fin n) : Node := a[x.val]?.getD (unseen n)

def Follows (a : Array Node) : List (Fin n) → Prop
  | [] => True
  | x::l => (node a x).2.1 = tip l ∧ Follows a l

theorem Follows.congr {b : Array Node} (h : Follows a l)
    (agree : ∀ x ∈ l, node b x = node a x) : Follows b l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [Follows,agree x (by simp)]
    exact ⟨h.1,ih h.2 (fun _ mem => agree _ (List.mem_cons_of_mem _ mem))⟩

structure Stored (t : Tour n) (k : Fin n → ℕ) (a : Array Node) : Prop where
  size : a.size = n
  missing : ∀ x ∉ t.seen, (node a x).1 = n
  known : ∀ x ∈ t.seen, (node a x).1 = t.rank x ∧ (node a x).2.2 = k x
  parents : Follows a t.stack

namespace Stored

theorem init (n : ℕ) :
    Stored (Tour.empty n) (fun _ => 0) (Array.replicate n (unseen n)) := by
  refine ⟨Array.size_replicate,?_,by simp [Tour.empty],trivial⟩
  intro x _
  simp [node,unseen]

theorem test (h : Stored t k a) (ord : t.Ordered) (x : Fin n) :
    (node a x).1 = n ↔ x ∉ t.seen := by
  refine ⟨fun eq mem => ?_,h.missing x⟩
  rw [(h.known _ mem).1] at eq
  have bound := ord.bound x mem
  have num := card_le_univ t.seen
  rw [Fintype.card_fin] at num
  omega

theorem enter (h : Stored t k a) (ord : t.Ordered) (fresh : v ∉ t.seen) (j : ℕ) :
    Stored (t.enter v) (Function.update k v j)
      (a.setIfInBounds v.val (t.seen.card,tip t.stack,j)) := by
  let b := a.setIfInBounds v.val (t.seen.card,tip t.stack,j)
  have size : b.size = n := Array.size_setIfInBounds.trans h.size
  have same (x : Fin n) (ne : x ≠ v) : node b x = node a x := by
    have nv : v.val ≠ x.val := fun eq => ne (Fin.ext eq.symm)
    simp [node,b,nv]
  have hit : node b v = (t.seen.card,tip t.stack,j) := by simp [node,b,h.size]
  refine ⟨size,?_,?_,?_⟩
  · intro x miss
    rw [same _ (fun eq => miss (mem_insert.mpr (.inl eq)))]
    exact h.missing _ (fun mem => miss (mem_insert_of_mem mem))
  · intro x mem
    rcases mem_insert.mp mem with eq|old
    · rw [eq,hit,Tour.new_rank,Function.update_self]
      exact ⟨rfl,rfl⟩
    rw [same x (Tour.old_ne fresh old),Tour.old_rank fresh old,
      Function.update_of_ne (Tour.old_ne fresh old)]
    exact h.known _ old
  · change Follows b (v :: t.stack)
    rw [Follows,hit]
    exact ⟨rfl,h.parents.congr (fun _ mem => same _ (Tour.old_ne fresh (ord.seen _ mem)))⟩

theorem leave (h : Stored t k a) (head : t.stack = v :: l) :
    (node a v).2.1 = tip l ∧ Stored (t.leave v l) k a := by
  have p := h.parents
  rw [head,Follows] at p
  exact ⟨p.1,⟨h.size,h.missing,h.known,p.2⟩⟩

end Stored

structure Written (m : ℕ) (t : Tour n) (k : Fin n → ℕ) (z : Array Row) : Prop where
  size : z.size = capacity n m
  closed : ∀ x, t.Done x → row z (k x) = (true,t.span x)
  rest : ∀ i, (∀ x, t.Done x → k x ≠ i) → row z i = blank

theorem row_write (z : Array Row) (i : ℕ) (r : Row) (j : ℕ) (hi : i < z.size) :
    row (z.setIfInBounds i r) j = if i = j then r else row z j := by
  by_cases eq : i = j
  · subst j
    simp [row,hi]
  simp [row,eq]

namespace Written

theorem init (n m : ℕ) : Written m (Tour.empty n) (fun _ => 0)
    (Array.replicate (capacity n m) blank) := by
  refine ⟨Array.size_replicate,by simp [Tour.Done,Tour.empty],?_⟩
  intro i _
  simp only [row,Array.getElem?_replicate]
  split <;> rfl

theorem enter (h : Written m t k z) (fresh : v ∉ t.seen) (j : ℕ) :
    Written m (t.enter v) (Function.update k v j) z := by
  refine ⟨h.size,?_,?_⟩
  · intro x hx
    have done := (Tour.done_enter fresh).mp hx
    rw [Function.update_of_ne (Tour.old_ne fresh done.1),h.closed _ done,
      Tour.span,Tour.span,Tour.old_rank fresh done.1]
    rfl
  · intro i missing
    apply h.rest
    intro x done
    have ne := missing _ ((Tour.done_enter fresh).mpr done)
    rwa [Function.update_of_ne (Tour.old_ne fresh done.1)] at ne

theorem leave (h : Written m t k z) {D : Finset (Edge m)} {c : Greedy.Color n}
    (ord : t.Ordered) (tickets : Tickets t.seen D c k) (head : t.stack = v :: l) :
    Written m (t.leave v l) k (z.setIfInBounds (k v) (true,t.rank v,t.seen.card)) := by
  have act : v ∈ t.stack := by simp [head]
  have sv := ord.seen _ act
  have bound := tickets.bounds sv
  have kv : k v < z.size := by rw [h.size,capacity]; omega
  refine ⟨Array.size_setIfInBounds.trans h.size,?_,?_⟩
  · intro x hx
    rw [row_write _ _ _ _ kv]
    rcases (ord.done_leave head).mp hx with eq|old
    · simp [eq,Tour.span,Tour.leave]
    have ne : x ≠ v := by rintro rfl; exact old.2 act
    have diff : k v ≠ k x := fun eq => ne (tickets.inj _ old.1 _ sv eq.symm)
    simp [diff,h.closed _ old,Tour.span,Tour.leave,ne]
  · intro i miss
    have ne := miss v ((ord.done_leave head).mpr (Or.inl rfl))
    rw [row_write _ _ _ _ kv,ite_eq_right ne]
    exact h.rest i (fun _ old => miss _ ((ord.done_leave head).mpr (Or.inr old)))

end Written
end GMP.Tree
