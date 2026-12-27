import GeneralMatching.Forest.Parts

/-!
無向辺の添字による表示。同じ辺番号について、葉の端点、現在の根、子など
参照先を変える。二部に分けない一つの頂点リストで重複を検査する。
-/
namespace GM
open Finset

structure Ends where
  a : ℕ → ℕ
  b : ℕ → ℕ

def Ends.rename (g : Ends) (f : ℕ → ℕ) : Ends := ⟨f ∘ g.a,f ∘ g.b⟩
def Ends.atVertex (g : Ends) (e i : ℕ) := g.a e = i ∨ g.b e = i
def Ends.joins (g : Ends) (i e j : ℕ) :=
  (g.a e = i ∧ g.b e = j) ∨ (g.b e = i ∧ g.a e = j)
def Ends.adj (g : Ends) (E : Nodes) : Link := fun i j => ∃ e ∈ E, g.joins i e j
def Ends.out (g : Ends) (e : ℕ) := g.a e ≠ g.b e
def Ends.vertices (g : Ends) (M : List ℕ) := M.map g.a ++ M.map g.b

structure Network extends Ends where
  V : Nodes
  E : Nodes
  w : ℕ → ℝ
  bounds : ∀ e ∈ E, a e ∈ V ∧ b e ∈ V
  distinct : ∀ e ∈ E, a e ≠ b e

structure Pairs (g : Ends) (M : List ℕ) (S : Nodes) : Prop where
  once : (g.vertices M).Nodup
  covers : (g.vertices M).toFinset = S

def OnEdges (E : Nodes) (M : List ℕ) := ∀ e ∈ M, e ∈ E

structure Spans (G : Network) (M : List ℕ) : Prop extends Pairs G.toEnds M G.V where
  uses : OnEdges G.E M

def PriceOf (G : Network) (M : List ℕ) := ∑ i ∈ M.toFinset, G.w i

variable {G : Network} {g k : Ends} {M N : List ℕ} {S T : Nodes} {i e j : ℕ}

namespace Ends

theorem joins.symm (h : g.joins i e j) : g.joins j e i := h.elim
  (fun t => Or.inr t.symm) (fun t => Or.inl t.symm)

theorem joins.rename (h : g.joins i e j) (f : ℕ → ℕ) : (g.rename f).joins (f i) e (f j) :=
  h.imp (fun t => ⟨congrArg f t.1,congrArg f t.2⟩)
    (fun t => ⟨congrArg f t.1,congrArg f t.2⟩)

theorem joins.left (h : g.joins i e j) : g.atVertex e i :=
  h.elim (fun t => .inl t.1) (fun t => .inr t.1)

theorem joins.right (h : g.joins i e j) : g.atVertex e j := h.symm.left

theorem joins.eval {A : Type} [AddCommMonoid A] (h : g.joins i e j) (f : ℕ → A) :
    f (g.a e)+f (g.b e) = f i+f j := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact add_comm ..

theorem joins.ne (h : g.joins i e j) (ne : i ≠ j) : g.out e := by
  unfold out
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact ne | exact ne.symm

theorem adj.symm (h : g.adj S i j) : g.adj S j i := by
  obtain ⟨e,he,t⟩ := h
  exact ⟨e,he,t.symm⟩

theorem atVertex.exists (h : g.atVertex e i) : ∃ j, g.joins i e j :=
  h.elim (fun a => ⟨_,.inl ⟨a,rfl⟩⟩) (fun b => ⟨_,.inr ⟨b,rfl⟩⟩)

@[simp] theorem length (g : Ends) (M : List ℕ) : (g.vertices M).length = 2*M.length := by
  simp [vertices,two_mul]

theorem mem_vertices : i ∈ g.vertices M ↔ ∃ e ∈ M, g.atVertex e i := by
  simp only [vertices,List.mem_append,List.mem_map,atVertex]
  constructor
  · rintro (⟨e,h,a⟩|⟨e,h,b⟩)
    · exact ⟨e,h,.inl a⟩
    · exact ⟨e,h,.inr b⟩
  · rintro ⟨e,h,a|b⟩
    · exact .inl ⟨e,h,a⟩
    · exact .inr ⟨e,h,b⟩

end Ends

namespace Pairs

theorem card (h : Pairs g M S) : S.card = 2*M.length := by
  rw [←h.covers,List.toFinset_card_of_nodup h.once,Ends.length]

theorem mem (h : Pairs g M S) : i ∈ S ↔ ∃ e ∈ M, g.atVertex e i := by
  rw [←h.covers,List.mem_toFinset,Ends.mem_vertices]

theorem left (h : Pairs g M S) (he : e ∈ M) : g.a e ∈ S := h.mem.mpr ⟨e,he,.inl rfl⟩
theorem right (h : Pairs g M S) (he : e ∈ M) : g.b e ∈ S := h.mem.mpr ⟨e,he,.inr rfl⟩
theorem nodup (h : Pairs g M S) : M.Nodup := (List.nodup_append.mp h.once).1.of_map _

theorem unique (h : Pairs g M S) {d : ℕ} (he : e ∈ M) (hd : d ∈ M)
    (xe : g.atVertex e i) (xd : g.atVertex d i) : e = d := by
  obtain ⟨a,b,w⟩ := List.nodup_append.mp h.once
  rcases xe with s|s <;> rcases xd with t|t
  · exact List.inj_on_of_nodup_map a he hd (s.trans t.symm)
  · exact (w _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem hd) (s.trans t.symm)).elim
  · exact (w _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem he) (t.trans s.symm)).elim
  · exact List.inj_on_of_nodup_map b he hd (s.trans t.symm)

theorem out (h : Pairs g M S) (he : e ∈ M) : g.out e :=
  (List.nodup_append.mp h.once).2.2 _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem he)

theorem of_cover (hc : ∀ i ∈ S, ∃ e ∈ M, g.atVertex e i) (hlen : 2*M.length ≤ S.card) :
    Pairs g M S := by
  have sub : S ⊆ (g.vertices M).toFinset :=
    fun _ hi => List.mem_toFinset.mpr (Ends.mem_vertices.mpr (hc _ hi))
  rw [← Ends.length g] at hlen
  have len := List.toFinset_card_le (g.vertices M)
  have eq := eq_of_subset_of_card_le sub (len.trans hlen)
  refine ⟨?_,eq.symm⟩
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m:=(g.vertices M : Multiset ℕ))).mp
  exact le_antisymm len (hlen.trans (card_le_card sub))

theorem nil (g : Ends) : Pairs g [] ∅ := ⟨by simp [Ends.vertices],by simp [Ends.vertices]⟩

theorem append (h : Pairs g M S) (k : Pairs g N T) (dis : Disjoint S T) :
    Pairs g (M++N) (S∪T) := by
  apply of_cover
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨e,he,hm⟩ := h.mem.mp hi
      exact ⟨e,List.mem_append_left _ he,hm⟩
    · obtain ⟨e,he,hm⟩ := k.mem.mp hi
      exact ⟨e,List.mem_append_right _ he,hm⟩
  · rw [List.length_append,card_union_of_disjoint dis,h.card,k.card,Nat.mul_add]

theorem single (h : g.joins i e j) (ne : i ≠ j) : Pairs g [e] {i,j} := by
  apply of_cover
  · intro v hv
    rcases mem_insert.mp hv with rfl|hw
    · exact ⟨e,List.mem_singleton_self _,h.left⟩
    · obtain rfl := mem_singleton.mp hw
      exact ⟨e,List.mem_singleton_self _,h.right⟩
  · simp [ne]

theorem sum {A : Type} [AddCommMonoid A] (h : Pairs g M S) (z : ℕ → A) :
    ∑ e ∈ M.toFinset, (z (g.a e)+z (g.b e)) = ∑ i ∈ S, z i := by
  rw [List.sum_toFinset _ h.nodup,List.sum_map_add,←h.covers,List.sum_toFinset _ h.once,
    Ends.vertices,List.map_append,List.sum_append,List.map_map,List.map_map]
  rfl

theorem of_sublist (h : Pairs g M S) (s : N.Sublist M) :
    Pairs g N (g.vertices N).toFinset :=
  ⟨h.once.sublist ((s.map _).append (s.map _)),rfl⟩

end Pairs
end GM
