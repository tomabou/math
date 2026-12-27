import GeneralMatching.Grouping.Partition

/-!
森の格納。各行は節点番号と、子・指定辺の対を並べた列。
親は子よりも前に置く。価格とは別に格納するので両方の走査順が使える。
-/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

abbrev Listing := List Named
def cells (l : Listing) := (l.map fun a => a.2.length).sum
def numbered (l : Listing) := l.map Prod.fst

structure Ordered (F : Tree) (K : Cycles) (l : Listing) : Prop where
  list : Catalog F.I (named K) l
  before : l.Pairwise fun a b => a.1 ∉ F.C b.1

variable {l r : Listing}

theorem Catalog.mask {α : Type} {f : ℕ → α} {w : List α} {p : α → Bool}
    (h : Catalog S f w) (sub : U ⊆ S) (eq : ∀ i ∈ S, p (f i) ↔ i ∈ U) :
    Catalog U f (w.filter p) := by
  have a : (S.filter fun i => p (f i)) = U := by
    ext i
    exact ⟨fun t => (eq i (mem_filter.mp t).1).mp (mem_filter.mp t).2,
      fun t => mem_filter.mpr ⟨sub t,(eq i (sub t)).mpr t⟩⟩
  rw [←a]; exact h.restrict p

theorem Catalog.numbered (h : Catalog S (named K) l) : Catalog S id (GM.numbered l) :=
  h.map Prod.fst

theorem Design.kids (d : Design F G K) (hi : i ∈ F.I) : pathV (K i) = F.C i := by
  by_cases hl : i ∈ F.leaves
  · rw [d.empty _ hl,(Tree.mem_leaf.mp hl).2]; rfl
  exact (d.cycle _ (Tree.mem_branch.mpr ⟨hi,hl⟩)).covers

theorem Design.child_order (d : Design F G K) (hi : i ∈ F.I) :
    Catalog (F.C i) id (verts (K i)) := by
  rw [←d.kids hi]
  apply Catalog.ids
  by_cases hl : i ∈ F.leaves
  · rw [d.empty _ hl]; exact List.nodup_nil
  exact (d.cycle _ (Tree.mem_branch.mpr ⟨hi,hl⟩)).once

theorem Design.owner (d : Design F G K) (hi : i ∈ F.I) (he : e ∈ support K i) :
    i ∈ F.branch :=
  Tree.mem_branch.mpr ⟨hi,fun hl => by rw [mem_support,d.empty _ hl] at he; exact List.not_mem_nil he⟩

theorem Design.owners (d : Design F G K) : Parts (links F K) F.I (support K) := by
  apply Parts.members
  · exact fun i hi e he => mem_links.mpr ⟨i,d.owner hi he,he⟩
  · intro e he
    obtain ⟨i,hi,t⟩ := mem_links.mp he
    exact ⟨i,F.branch_sub hi,t⟩
  · intro i hi j hj e a b
    exact Tree.between_unique hi hj (d.between (d.owner hi a) a) (d.between (d.owner hj b) b)

theorem cells_sum (c : Catalog S (named K) l) : cells l = ∑ i ∈ S, (K i).length :=
  c.sum (fun p => p.2.length)

namespace Ordered
variable (x : Ordered F K l)
include x

theorem keys : Catalog F.I id (numbered l) := x.list.numbered

theorem length : l.length = F.I.card := x.list.length

theorem parts (d : Design F G K) : cells l + F.R.card = F.I.card := by
  rw [cells_sum x.list,sum_congr rfl (fun i hi => d.length hi)]
  exact F.child_total

theorem count (d : Design F G K) : cells l ≤ l.length := by
  rw [x.length]
  exact (Nat.le_add_right _ _).trans_eq (x.parts d)

theorem keep (k : F.Keep U) (p : Named → Bool)
    (eq : ∀ i ∈ F.I, p (named K i) ↔ i ∈ U) : Ordered k.prune K (l.filter p) :=
  ⟨x.list.mask k.small eq,x.before.filter p⟩

theorem grow (P : F.Fold) (t : Catalog P.fresh (named L) r) (old : ∀ i ∈ F.I, L i = K i) :
    Ordered P.grow L (r++l) := by
  have dis : Disjoint P.fresh F.I := disjoint_sdiff.symm
  have eq : P.grow.I = P.fresh ∪ F.I := by
    change F.I ∪ P.B = (P.B \ F.I) ∪ F.I
    ext i; simp; tauto
  have earlier (a) (ha : a ∈ r) (b) (hb : b ∈ r ++ l) : a.1 ∉ P.grow.C b.1 := by
    obtain ⟨i,hi,rfl⟩ := t.mem.mp ha
    have miss (j) (hj : j ∈ P.B) (hn : j ∉ F.I) : i ∉ P.grow.C j := by
      rw [show P.grow.C j = P.block j from if_neg hn]
      exact fun e => (mem_sdiff.mp hi).2 (F.roots (P.parts.sub hj e))
    rcases List.mem_append.mp hb with h|h
    · obtain ⟨j,hj,rfl⟩ := t.mem.mp h
      exact miss j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
    · obtain ⟨j,hj,rfl⟩ := x.list.mem.mp h
      change i ∉ P.children j
      rw [P.child_eq hj]
      exact fun e => (mem_sdiff.mp hi).2 (F.kids _ hj e)
  refine ⟨?_,List.pairwise_append.mpr ⟨?_,?_,fun a ha b hb =>
    earlier _ ha _ (List.mem_append_right _ hb)⟩⟩
  · rw [eq]
    exact t.append (x.list.congr (fun i hi => by rw [named,old _ hi]; rfl)) dis
  · rw [List.pairwise_iff_getElem]
    exact fun i j hi hj _ => earlier _ (List.getElem_mem _) _
      (List.mem_append_left _ (List.getElem_mem _))
  · refine x.before.imp_of_mem ?_
    intro a b _ hb h
    obtain ⟨j,hj,rfl⟩ := x.list.mem.mp hb
    change a.1 ∉ P.children j
    rw [P.child_eq hj]
    exact h

end Ordered
end
end GM
