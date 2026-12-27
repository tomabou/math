import GeneralMatching.Visit.NeighboursCode

/-! 部分木の走査。スタックの表す未処理の葉と出力済みの葉がちょうど指定された集合である。 -/
namespace GM.Visit
open Finset WM Search Owner Alarm
noncomputable section

abbrev Rings := Trie.T Ports
abbrev Stack := List ℕ × List ℕ
def ringAt (n : ℕ) (c : Rings) (i : ℕ) := Trie.bucket n c i
def Hinges (n : ℕ) (F : Tree) (K : Cycles) (c : Rings) := RealizesAt n c F.I K

def pending (F : Tree) (a : ℕ → ℕ) (i : ℕ) := ∑ v ∈ F.tips i, a v

structure Front (F : Tree) (S : Nodes) (x : Stack) : Prop where
  small : ∀ i ∈ x.1, i ∈ F.I
  cover : ∀ a : ℕ → ℕ, (x.1.map (pending F a)).sum + (x.2.map a).sum = ∑ v ∈ S, a v

def next (i : ℕ) (p : Ports) (l r : List ℕ) : Stack :=
  if p.head?.isSome then (verts p ++ l,r) else (l,i::r)

variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T U : Nodes}
  {l r m : List ℕ}
variable {c : Rings} {x : Stack} {p : Ports}

theorem Hinges.at_node (h : Hinges n F K c) (hi : i ∈ F.I) :
    ringAt n c i = K i := RealizesAt.lookup h hi _

theorem Front.init (sub : T ⊆ F.R) (x : Catalog T id l) (parts : Parts S T F.tips) :
    Front F S (l,[]) := by
  constructor
  · intro i hi
    obtain ⟨_,h,rfl⟩ := x.mem.mp hi
    exact F.roots (sub h)
  · intro a; rw [x.sum,parts.sum]; exact Nat.add_zero _

theorem Front.step (h : Front F S (i::l,r)) (d : Design F G K) :
    Front F S (next i (K i) l r) := by
  have hi := h.small i List.mem_cons_self
  have small (j) (hj : j ∈ l) := h.small j (List.mem_cons_of_mem i hj)
  have t := d.child_order hi
  unfold next
  split
  · next h' =>
    have hb := (fork_iff d hi).mp h'
    constructor
    · intro j hj
      rcases List.mem_append.mp hj with a|a
      · obtain ⟨k,hk,rfl⟩ := t.mem.mp a; exact F.kids i hi hk
      exact small _ a
    · intro a
      have eq : pending F a i = ( (verts (K i)).map (pending F a)).sum := by
        rw [t.sum,pending,(Tree.child_tips hb).sum]; rfl
      have old := h.cover a
      simp only [List.map_cons,List.sum_cons,eq] at old
      simp only [List.map_append,List.sum_append,old]
  · next h' =>
    have hl : i ∈ F.leaves := by
      by_contra no; exact h' ((fork_iff d hi).mpr (Tree.mem_branch.mpr ⟨hi,no⟩))
    refine ⟨small,?_⟩
    intro a
    have old := h.cover a
    have eq : pending F a i = a i := by rw [pending,Tree.leaf_tips hl,sum_singleton]
    simp only [List.map_cons,List.sum_cons,eq] at *
    omega

theorem Front.finished (h : Front F S ([],l)) : Catalog S id l := by
  have size : l.length = S.card := by
    have eq := h.cover (fun _ => 1)
    simpa using eq
  have sub : S ⊆ l.toFinset := by
    intro i hi
    by_contra no
    have ne : i ∉ l := fun h => no (List.mem_toFinset.mpr h)
    have q : l.map (fun j => if j = i then 1 else 0) = l.map (fun _ => (0:ℕ)) :=
      List.map_congr_left fun j hj => if_neg (fun e : j = i => ne (e ▸ hj))
    have eq := h.cover (fun j => if j = i then 1 else 0)
    simp [q,hi] at eq
  have le := List.toFinset_card_le l
  have eq := eq_of_subset_of_card_le sub (le.trans_eq size)
  rw [eq]
  apply Catalog.ids
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(l : Multiset ℕ))).mp
  exact le_antisymm le (size.le.trans (card_le_card sub))

end
end GM.Visit

