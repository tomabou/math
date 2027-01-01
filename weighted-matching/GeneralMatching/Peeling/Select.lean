import GeneralMatching.Peeling.Board

/-!
次数一の辺を除くとき、未使用の両端なら相手を A へ入れる。
すでに A に接する辺はそのまま除く。C を空にできる弱い形の
分解で、各 A の点は相異なる一点成分に用意した対応先を持つ。
-/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}
open WM

abbrev Choice := Trie.T Bool × List ℕ
def initial : Choice := (.empty,[])
def marked (n : ℕ) (z : Choice) (i : ℕ) := Trie.lookup n z.1 i false
def add (n : ℕ) (z : Choice) (e j : ℕ) : Choice := (Trie.put n z.1 (j,true),e::z.2)
def claim (n : ℕ) (z : Choice) (i e j : ℕ) :=
  if marked n z i || marked n z j then z else add n z e j

def Covered (g : Ends) (A E : Nodes) := ∀ e ∈ E, g.a e ∈ A ∨ g.b e ∈ A

structure Selected (g : Ends) (E : Nodes) (n : ℕ) (z : Choice) (A B : Nodes) : Prop where
  note : ∀ i < 2^n, marked n z i ↔ i ∈ A
  apart : Disjoint A B
  used : OnEdges E z.2
  pairs : Pairs g z.2 (A ∪ B)
  balance : B.card = A.card
  assigns : ∃ f, Assign A B (g.adj E) f

variable {z : Choice}

theorem Covered.mono (h : Covered g A E) (sub : A ⊆ S) : Covered g S E :=
  fun e he => (h e he).imp (fun h => sub h) (fun h => sub h)

theorem Covered.union (h : Covered g A E) (r : Covered g A T) : Covered g A (E∪T) :=
  fun e he => (mem_union.mp he).elim (h e) (r e)

theorem Covered.joined (h : Covered g A E) (he : e ∈ E) (a : g.joins i e j) :
    i ∈ A ∨ j ∈ A := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h e he
  · exact (h e he).symm

theorem selected_initial (g : Ends) (E : Nodes) (n : ℕ) : Selected g E n initial ∅ ∅ :=
  ⟨by simp [marked,initial,Trie.lookup],by simp,by simp [OnEdges,initial],
    by simpa [initial] using Pairs.nil g,rfl,id,Assign.empty ..⟩

namespace Selected
variable (h : Selected g E n z A B)
include h

theorem subset : A ∪ B ⊆ seen g E := by
  intro i hi
  obtain ⟨e,he,hv⟩ := h.pairs.mem.mp hi
  exact mem_seen.mpr ⟨_,h.used _ he,hv⟩

theorem extend (ft : Fit g n E) (he : e ∈ E) (a : g.joins i e j)
    (ni : i ∉ A ∪ B) (nj : j ∉ A ∪ B) :
    Selected g E n (add n z e j) (insert j A) (insert i B) := by
  have ne := open_edge ft.clean he a
  obtain ⟨ia,ib⟩ := not_or.mp (mt mem_union.mpr ni)
  obtain ⟨ja,jb⟩ := not_or.mp (mt mem_union.mpr nj)
  have small := ft.vertices j (mem_seen.mpr ⟨_,he,a.right⟩)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    by_cases eq : v = j
    · subst v; simp [marked,add,Trie.lookup,Trie.put]
    simp only [add,marked,Trie.lookup,Trie.put,Trie.get_set_ne _ _ _ small hv eq,
      mem_insert,or_iff_right eq]
    exact h.note _ hv
  · simp [h.apart,ia,jb,ne]
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact he
    exact h.used _ hm
  · have eq : insert j A ∪ insert i B = ({i,j}:Nodes) ∪ (A∪B) := by
      ext v; simp
    rw [eq]
    exact (Pairs.single a ne).append h.pairs (by simp [ia,ib,ja,jb])
  · rw [card_insert_of_notMem ib,card_insert_of_notMem ja,h.balance]
  · obtain ⟨f,ok⟩ := h.assigns
    let f' := Function.update f j i
    have eq (v) (hv : v ∈ A) : f' v = f v :=
      Function.update_of_ne (fun eq : v = j => ja (eq ▸ hv)) ..
    have same : f' j = i := Function.update_self ..
    have miss (v) (hv : v ∈ A) : f' v ≠ i := by
      rw [eq _ hv]; exact fun t => ib (t ▸ ok.maps _ hv)
    refine ⟨f',fun v hv => ?_,fun v hv => ?_,fun v hv u hu et => ?_⟩
    · rcases mem_insert.mp hv with rfl|ha
      · rw [same]; exact mem_insert_self ..
      rw [eq _ ha]; exact mem_insert_of_mem (ok.maps _ ha)
    · rcases mem_insert.mp hv with rfl|ha
      · rw [same]; exact ⟨_,he,a.symm⟩
      rw [eq _ ha]; exact ok.edge _ ha
    · rcases mem_insert.mp hv with rfl|ha
      · rcases mem_insert.mp hu with rfl|hb
        · rfl
        exact (miss u hb (et.symm.trans same)).elim
      rcases mem_insert.mp hu with rfl|hb
      · exact (miss v ha (et.trans same)).elim
      rw [eq _ ha,eq _ hb] at et
      exact ok.inj ha hb et

theorem next (ft : Fit g n E) (he : e ∈ E) (a : g.joins i e j)
    (ni : i ∉ B) (nj : j ∉ B) :
    ∃ A' B', Selected g E n (claim n z i e j) A' B' ∧ A ⊆ A' ∧ B ⊆ B' ∧
      A' ⊆ insert j A ∧ B' ⊆ insert i B ∧ Covered g A' {e} := by
  have cmp (S : Nodes) (t : i ∈ S ∨ j ∈ S) : Covered g S {e} := by
    intro d hd
    rw [mem_singleton.mp hd]
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t
    · exact t.symm
  have low := ft.vertices i (mem_seen.mpr ⟨_,he,a.left⟩)
  have high := ft.vertices j (mem_seen.mpr ⟨_,he,a.right⟩)
  simp only [claim,Bool.or_eq_true,h.note i low,h.note j high]
  split
  · next t => exact ⟨_,_,h,Subset.rfl,Subset.rfl,subset_insert ..,subset_insert ..,cmp _ t⟩
  · next t =>
    have ch := h.extend ft he a (by simp [ni,(not_or.mp t).1]) (by simp [nj,(not_or.mp t).2])
    exact ⟨_,_,ch,subset_insert ..,subset_insert ..,Subset.rfl,Subset.rfl,
      cmp _ (.inr (mem_insert_self ..))⟩

end Selected
end
end GM.Peel
