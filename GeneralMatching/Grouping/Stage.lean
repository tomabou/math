import GeneralMatching.Grouping.InputCode

/-!
保存するのは森、実価格、新しい節点と記録のマスク、印、根でのマッチング。
分解や実行中の証明用の量はメモリに置かない。
-/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}


open WM

abbrev Stage := Listing × Reals × Bits × Bits × Reals × List ℕ

structure Space (n Q : ℕ) (G : Network) : Prop where
  nodes : 65*G.V.card ≤ Q
  edges : G.E ⊆ range Q
  big : 4*Marks.size Q ≤ 2^n

def PricesAt (n : ℕ) (s : Reals) (p : ℕ → ℝ) :=
  ∀ i < 2^n, Trie.price n s i = p i
def MarksAt (n : ℕ) (s : Reals) (t : ℕ → ℕ) :=
  PricesAt n s (fun i => (t i:ℝ))

structure Current (n : ℕ) (G : Network) (u : Stage) (F : Tree) (K : Cycles)
    (T N : Nodes) (m : Market) (p : ℕ → ℝ) (t : ℕ → ℕ) (D : ℕ) : Prop where
  base : Base F G K T (F.branch \ N) p
  complete : Complete F G.toEnds K T
  parts : Partition F G T N m
  marks : Marked F G m D t
  space : F.I ⊆ range (2*G.V.card)
  order : Ordered F K u.1
  price : ∀ i ∈ F.I, Trie.price n u.2.1 i = p i
  fresh : Mask n u.2.2.1 N
  record : Mask n u.2.2.2.1 T
  count : MarksAt n u.2.2.2.2.1 t
  pairs : RootPairs F G T u.2.2.2.2.2 m.deficit

def Tracks (n : ℕ) (G : Network) (u : Stage) (k d a : ℕ) : Prop :=
  ∃ F K T N m p t, Current n G u F K T N m p t (Phase.width G.V.card k) ∧
    d = m.deficit ∧ a = ∑ i ∈ m.V, t i

variable {k Q D : ℕ} {l r : Listing} {v : List ℕ} {w : Rows3}
  {p : ℕ → ℝ} {t : ℕ → ℕ} {m : Market} {values : Values}

namespace Space
variable (c : Space n Q G)
include c

theorem capacity : Q ≤ 2^n := by
  have := c.big; unfold Marks.size at this; omega

theorem small : 2*G.V.card ≤ Q := by have := c.nodes; omega
theorem limit : 2*G.V.card ≤ 2^n := c.small.trans c.capacity
theorem room (h : F.I ⊆ range (2*G.V.card)) : Short n F.I := (Short.range c.limit).sub h
theorem fit : Short n G.E := (Short.range c.capacity).sub c.edges
theorem width (hk : 0 < k) (le : k ≤ G.V.card) : Phase.width G.V.card k ≤ Q :=
  (Nat.le_mul_of_pos_right _ hk).trans ((Phase.width_bounds hk le).2.trans c.nodes)

end Space

theorem Current.equal {s : Stage} (h : Current n G s F K T N m p t D) :
    N = F.branch \ (F.branch \ N) := by
  ext i
  have : i ∈ N → i ∈ F.branch := fun hi => h.parts.branch hi
  simp only [mem_sdiff]; tauto

theorem Catalog.prices (c : Catalog S (fun i => (i,p i)) values) (sm : Short n S) :
    PricesAt n (Trie.table n values) (slice S p) := by
  intro i hi
  by_cases hm : i ∈ S
  · exact ((c.table sm).price hm).trans (if_pos hm).symm
  rw [slice,if_neg hm,Trie.price,Trie.lookup,c.absent sm hi hm]; rfl

theorem Catalog.marks (c : Catalog m.V (fun i => (i,(t i:ℝ))) values) (sm : Short n m.V)
    (out : ∀ i ∉ m.V, t i = 0) : MarksAt n (Trie.table n values) t := by
  intro i hi
  rw [c.prices sm i hi,slice]
  split
  · rfl
  · simp [out i ‹_›]

def history (l : Listing) (w : Rows3) :=
  w.map Prod.fst ++ (l.flatMap (entries Prod.snd)).map Prod.fst

theorem history_mem (d : Design F G K) (x : Ordered F K l) (c : Catalog T (row g) w) :
    i ∈ history l w ↔ i ∈ used F K T := by
  have first : Catalog T id (w.map Prod.fst) := c.map Prod.fst
  rw [history,List.mem_append,←List.mem_toFinset (l:=w.map Prod.fst),
    first.indices.2,mem_used]
  apply or_congr_right'
  intro _
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨j,hj,rfl⟩ := x.list.mem.mp ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    have hm : p.2 ∈ support K j := mem_support.mpr (List.mem_map_of_mem hp)
    exact d.owners.sub hj hm
  · intro hi
    obtain ⟨j,hj,hp⟩ := mem_links.mp hi
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp (mem_support.mp hp)
    exact List.mem_map.mpr ⟨(p.2,j),List.mem_flatMap.mpr ⟨_,x.list.get (F.branch_sub hj),
      List.mem_map.mpr ⟨p,hp',rfl⟩⟩,rfl⟩

theorem history_mask (f : Frame F G K T) (x : Ordered F K l) (c : Catalog T (row g) w)
    (sm : Short n G.E) : Mask n (bag n (history l w)) (used F K T) :=
  fun _ hi => (bag_mem (fun _ hm => sm _ (f.valid_used ((history_mem f.toDesign x c).mp hm))) hi).trans
    (history_mem f.toDesign x c)

end
end GM

