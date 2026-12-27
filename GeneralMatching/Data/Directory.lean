import GeneralMatching.Data.Tables

/-! 親および指定辺の所有者の表。内側の列は全体で一度ずつ展開する。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}

open WM

def entries (key : Port → ℕ) (a : Named) := a.2.map fun p => (key p,a.1)
def directory (key : Port → ℕ) (n : ℕ) (l : Listing) : Indices :=
  Trie.table n (l.flatMap (entries key))
def locate (n : ℕ) (d : Indices) (i : ℕ) := Trie.lookup n d i i
def existsAt {α : Type} (n : ℕ) (d : Trie.T α) (i : ℕ) := (Trie.get n d i).isSome

structure IndexOf (n : ℕ) (d : Indices) (U : Nodes) (f : ℕ → ℕ) : Prop where
  present : RealizesAt n d U f
  missing : ∀ i < 2^n, i ∉ U → Trie.get n d i = none

variable {l : Listing} {d : Indices} {f : ℕ → ℕ} {D : ℕ → Nodes}

theorem IndexOf.has (h : IndexOf n d U f) (hi : i < 2^n) :
    existsAt n d i ↔ i ∈ U := by
  by_cases t : i ∈ U
  · simp [existsAt,h.present i t,t]
  · simp [existsAt,h.missing i hi t,t]

theorem IndexOf.get (h : IndexOf n d U f) (hi : i ∈ U) : locate n d i = f i :=
  h.present.lookup hi _

theorem IndexOf.out (h : IndexOf n d U f) (hi : i < 2^n) (hn : i ∉ U) : locate n d i = i := by
  rw [locate,Trie.lookup,h.missing _ hi hn]; rfl

theorem size_flat (key : Port → ℕ) (l : Listing) :
    (l.flatMap (entries key)).length = cells l := by
  simp only [List.length_flatMap,entries,List.length_map,cells]

theorem directory_ok (key : Port → ℕ) (c : Catalog S (named K) l)
    (p : Parts U S D) (eq : ∀ i ∈ S, D i = ((K i).map key).toFinset)
    (sm : Short n U) (name : ∀ i ∈ S, ∀ j ∈ D i, f j = i) :
    IndexOf n (directory key n l) U f := by
  let w := l.flatMap (entries key)
  have mem (a : ℕ × ℕ) : a ∈ w ↔ a.1 ∈ U ∧ a.2 = f a.1 := by
    constructor
    · intro ha
      obtain ⟨v,hv,r⟩ := List.mem_flatMap.mp ha
      obtain ⟨i,hi,rfl⟩ := c.mem.mp hv
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp r
      have hi' : key e ∈ D i := by
        rw [eq i hi]; exact List.mem_toFinset.mpr (List.mem_map_of_mem he)
      exact ⟨p.sub hi hi',(name i hi _ hi').symm⟩
    · rintro ⟨hu,v⟩
      obtain ⟨j,hj,hm⟩ := p.mem.mp hu
      rw [name _ hj _ hm] at v
      rw [eq j hj] at hm
      obtain ⟨e,he,t⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact List.mem_flatMap.mpr ⟨_,c.get hj,List.mem_map.mpr ⟨_,he,Prod.ext t v.symm⟩⟩
  have fit (b) (hb : b ∈ w) := sm _ ((mem b).mp hb).1
  refine ⟨?_,?_⟩
  · intro j hj
    exact Trie.table_eq fit ((mem (j,f j)).mpr ⟨hj,rfl⟩) fun v hv e =>
      ((mem v).mp hv).2.trans (congrArg f e.symm)
  · intro j hj no
    exact table_absent fit hj fun v hv e => no (e ▸ ((mem v).mp hv).1)

def parents (n : ℕ) (l : Listing) := directory Prod.fst n l
def owners (n : ℕ) (l : Listing) := directory Prod.snd n l

theorem parents_ok (x : Ordered F K l) (a : Design F G K) (sm : Short n F.I) :
    IndexOf n (parents n l) (F.I\F.R) F.parent :=
  directory_ok _ x.list F.parents (fun _ hi => (a.kids hi).symm)
    (sm.sub sdiff_subset) (fun _ hi _ hj => Tree.parent_eq hi hj)

theorem owners_ok (x : Ordered F K l) (a : Design F G K) (sm : Short n G.E) :
    IndexOf n (owners n l) (links F K) (Parts.owner F.I (support K)) :=
  directory_ok _ x.list a.owners (fun _ _ => rfl)
    (sm.sub a.valid) (fun _ hi _ hj => a.owners.owner_eq hi hj)

theorem Layout.collect {r : Listing} (h : Layout F g T N K n z A B H)
    (c : Catalog N (named K) r) (sm : Short n F.R) :
    IndexOf n (parents n r) (seen g H) h.fold.group :=
  directory_ok _ c h.label.vertices (fun _ _ => rfl) (sm.sub h.on_root)
    (fun _ hi _ hv => h.contracted hi hv)

theorem Layout.locate {r : Listing} (h : Layout F g T N K n z A B H)
    (c : Catalog N (named K) r) (sm : Short n F.R) (hi : i ∈ F.R) :
    GM.locate n (parents n r) i = h.fold.group i := by
  by_cases t : i ∈ seen g H
  · exact (h.collect c sm).get t
  rw [(h.collect c sm).out (sm _ hi) t,(h.loose (mem_sdiff.mpr ⟨hi,t⟩)).2]

end
end GM
