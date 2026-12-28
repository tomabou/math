import GMP.Tree.Machine

/-!
# Realization of each traversal state in scalar arrays
-/

namespace GMP.Tree

open Finset GMP.Cost GMP.Reduction.ArrayCode

variable {n m : ℕ} {a : Trail n m} {z : Machine} {G : Instance (Fin n) (Fin m)}
  {S : Finset (Edge m)} {e : Edge m} {u v : Fin n} {l : List (Fin n)}
  {q : Inbox n m} {r : Entries n m}

structure Encoded (a : Trail n m) (z : Machine) : Prop where
  left : z.left = a.left
  top : z.top = tip a.w.t.stack
  count : z.count = a.w.t.seen.card
  lists : Represents a.q (4*m) z.links
  stored : Stored a.w.t a.w.k z.nodes
  written : Written m a.w.t a.w.k z.rows

namespace Encoded

open Machine

theorem init {links : Links} (h : Represents q (4*m) links) :
    Encoded (Trail.init q) ((n,n,0),links,Array.replicate n (unseen n),
      Array.replicate (capacity n m) blank) :=
  ⟨rfl,rfl,by simp [Machine.count,Trail.init,Stage.empty,Tour.empty],h,
   Stored.init n,Written.init n m⟩

theorem active (h : Encoded a z) (head : a.w.t.stack = u :: l) : z.top = u.val := by
  rw [h.top,head,tip_cons]

theorem test (h : Encoded a z) (ord : a.w.t.Ordered) (x : Fin n) :
    fresh n z.nodes x.val = (decide (x ∉ a.w.t.seen),3) := by
  rw [fresh_eq]
  change (decide ((node z.nodes x).1 = n),3) = _
  simp only [h.stored.test ord x]

theorem skip (h : Encoded a z) :
    Encoded a.skip ((z.left-1,z.top,z.count),z.2) :=
  ⟨congrArg (fun i => i-1) h.left,h.top,h.count,h.lists,h.stored,h.written⟩

theorem start (h : Encoded a z) (ord : a.w.t.Ordered) (new : v ∉ a.w.t.seen) :
    Encoded (a.start v) (enter (z.left-1) v.val (rootId m v) z).1 := by
  rw [enter_eq,h.count,h.top]
  exact ⟨congrArg (fun i => i-1) h.left,rfl,(card_insert_of_notMem new).symm,
    h.lists,h.stored.enter ord new _,h.written.enter new _⟩

theorem advance {j : ℕ} (h : Encoded a z) (head : a.w.t.stack = u :: l)
    (rest : Chain z.links.1 (4*m) j r) :
    Encoded (a.discard u r) (Machine.advance j z).1 := by
  rw [advance_eq,h.active head]
  exact ⟨h.left,h.top,h.count,h.lists.pop u rest,h.stored,h.written⟩

theorem enterChild (h : Encoded a z) (ord : a.w.t.Ordered) (new : v ∉ a.w.t.seen)
    (u : Fin n) (e : Edge m) :
    Encoded ⟨a.w.child u v e,a.q,a.left⟩ (enter z.left v.val (inputId e) z).1 := by
  rw [enter_eq,h.count,h.top]
  exact ⟨h.left,rfl,(card_insert_of_notMem new).symm,h.lists,
    h.stored.enter ord new _,h.written.enter new _⟩

theorem pop (h : Encoded a z) (good : Stage.Sound G S a.w) (head : a.w.t.stack = v :: l) :
    Encoded (a.pop v l) (close n z).1 := by
  have sv := good.ord.seen v (by simp [head])
  obtain ⟨parent,st⟩ := h.stored.leave head
  obtain ⟨rank,name⟩ := h.stored.known _ sv
  rw [close_eq,h.active head]
  simp only [node] at parent rank name
  simp only [parent,rank,name,h.count]
  exact ⟨h.left,rfl,rfl,h.lists,st,h.written.leave good.ord good.tickets head⟩

end Encoded
end GMP.Tree
