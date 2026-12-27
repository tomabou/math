import GeneralMatching.Walk.Archive

/-! 閉路の登録と取り消し。最後の列挙順は新しい親を先頭に置き開いた節点を除いたもの。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def eraseRing (n : ℕ) (c : Rings) (z : ℕ) := Trie.set Trie.first n c z none
def addRing (n : ℕ) (c : Rings) (z : ℕ) (p : Ports) := Trie.put n c (z,p)
def prepend (book : Log) (z : ℕ) (p : Ports) : Log := ((z,p)::book.1,book.2.tail)

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ} {p : Ports}

variable {c : Rings} {book : Log}

namespace Archive
variable (h : Archive n m F K s c book) (room : 4*m ≤ 2^n)
include h room

theorem erase (hz : z ∈ F.I) :
    replay n (eraseRing n c z) book.1 =
      (replay n c book.1).filter fun x => decide (x.1 ≠ z) := by
  unfold replay
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  have a := (h.bounded _ hx).trans_le room
  have b := (Peel.Short.range room) _ (h.space hz)
  rw [alive,eraseRing,Trie.get_set _ _ _ b a]
  by_cases e : x.1 = z <;> simp [e,alive]

theorem cut (o : Unfold F y z) (inner : Inner s z) (drop : hidden o.tree s' ⊆ hidden F s) :
    Archive n m o.tree K s' (eraseRing n c z) book := by
  have hz := F.roots o.root
  have sm := (Peel.Short.range room).sub h.space
  refine ⟨?_,?_,h.bounded,h.distinct,h.fresh,h.size,?_⟩
  · intro i hi
    obtain ⟨ne,m⟩ := mem_erase.mp hi
    rw [eraseRing,Trie.get_set_ne _ _ _ (sm _ hz) (sm _ m) ne]; exact h.table _ m
  · rw [h.erase room hz]
    apply h.order.keep o.keep
    intro i hi; simp [named,hi]
  · have active : z ∈ hidden F s := mem_hidden.mpr
      ⟨hz,by rw [seen,Tree.own o.root]; exact not_outer inner⟩
    have lt : hidden o.tree s' ⊆ (hidden F s).erase z :=
      fun i hi => mem_erase.mpr ⟨(mem_erase.mp (hidden_sub _ _ hi)).1,drop hi⟩
    have := card_le_card lt
    have := card_erase_add_one active
    have := card_erase_add_one hz
    have := h.spare
    change _ ≤ (F.I.erase z).card + _; omega

theorem append (first : book.2 = z::l) :
    replay n (addRing n c z p) (prepend book z p).1 = (z,p) :: replay n c book.1 := by
  have v : z ∈ book.2 := by rw [first]; exact List.mem_cons_self
  have hz := h.fresh z v
  have keep : replay n (addRing n c z p) book.1 = replay n c book.1 := by
    apply List.filter_congr
    intro x hx
    have a := (h.bounded _ hx).trans_le room
    have ne : x.1 ≠ z := fun e => hz.2 (List.mem_map.mpr ⟨x,hx,e⟩)
    rw [alive,alive,addRing,Trie.put,Trie.get_set_ne _ _ _ (hz.1.trans_le room) a ne]
  change List.filter _ ((z,p)::book.1) = _
  rw [List.filter_cons_of_pos (by simp [alive,addRing,Trie.put,Trie.get_set_self])]
  exact congrArg _ keep

theorem join (o : Crown F G y T z p) (first : book.2 = z::l)
    (drop : hidden o.fold.grow s' ⊆ hidden F s) :
    Archive n m o.fold.grow (makeCycle K z p) s' (addRing n c z p) (prepend book z p) := by
  have q : z ∈ book.2 := by rw [first]; exact List.mem_cons_self
  have hz := (h.fresh z q).1
  have nd := h.distinct
  rw [first,List.nodup_cons] at nd
  refine ⟨?_,?_,?_,by simp [prepend,first,nd.2],?_,?_,?_⟩
  · intro i hi
    rw [o.nodes] at hi
    rcases mem_insert.mp hi with eq|hi
    · subst i; simp [addRing,Trie.put,Trie.get_set_self,makeCycle]
    have ne : i ≠ z := fun e => o.fresh (e ▸ hi)
    have s := (Peel.Short.range room) _ (h.space hi)
    rw [addRing,Trie.put,Trie.get_set_ne _ _ _ (hz.trans_le room) s ne,makeCycle,if_neg ne]
    exact h.table _ hi
  · rw [h.append room first]
    apply h.order.grow o.fold (r:=[(z,p)])
    · rw [o.extra]
      exact ⟨[z],by simp,by simp,by simp [named,makeCycle]⟩
    · exact fun i hi => if_neg (fun eq : i = z => o.fresh (eq ▸ hi))
  · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact hz
    exact h.bounded x hx
  · intro i hi
    simp only [prepend,first,List.tail_cons] at hi
    have a := h.fresh _ (first.symm ▸ List.mem_cons_of_mem z hi)
    refine ⟨a.1,?_⟩
    change i ∉ z::numbered book.1
    exact fun u => (List.mem_cons.mp u).elim (fun e => nd.1 (e ▸ hi)) a.2
  · have ht := h.size; rw [first,List.length_cons] at ht
    simp only [prepend,first,List.tail_cons,List.length_cons]; omega
  · have := h.spare
    have := card_le_card drop
    simp only [prepend,List.length_cons,o.nodes,card_insert_of_notMem o.fresh]; omega

end Archive
end
end GM.Walk

