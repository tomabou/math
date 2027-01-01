import GeneralMatching.Peeling.Walk
import GeneralMatching.Forest.PairCode

/-!
A に接した閉路はその点で切り、残りを順に処理する。
A に接していない閉路だけを一時縮約の対象として残す。
-/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}

def findA (n : ℕ) (z : Choice) (l : Ports) :=
  l.foldr (fun p u => if marked n z p.1 then some p.1 else u) none

def path (n : ℕ) (s : Board) (z : Choice) (l : Ports) :=
  l.foldl (fun z p => claim n z p.1 p.2 (other (entry n s p.2) p.1)) z

abbrev Record := Choice × List Ports

def checkRing (n : ℕ) (s : Board) (z : Record) (l : Ports) : Record :=
  (findA n z.1 l).elim (z.1,l::z.2) (fun i => (path n s z.1 (turn i l),z.2))

def splitRings (n : ℕ) (s : Board) (z : Choice) (q : List Ports) : Record :=
  q.foldl (checkRing n s) (z,[])

variable {s : Board} {z : Choice}

theorem findA_spec (h : Selected g E n z A B) (sm : Short n (pathV l)) :
    (findA n z l).elim (Disjoint (pathV l) A) (fun i => i ∈ pathV l ∧ i ∈ A) := by
  induction l with
  | nil => simp [findA,pathV,verts]
  | cons p l ih =>
    obtain ⟨i,e⟩ := p
    rw [pathV,verts_cons,List.toFinset_cons] at sm
    have lo := sm i (mem_insert_self ..)
    have tail := ih (fun v hv => sm v (mem_insert_of_mem hv))
    change (if marked n z i then some i else findA n z l).elim _ _ 
    rw [pathV,verts_cons,List.toFinset_cons]
    split
    · next yes => exact ⟨mem_insert_self ..,(h.note i lo).mp yes⟩
    · next no =>
      cases eq : findA n z l with
      | none =>
        rw [eq] at tail
        exact disjoint_insert_left.mpr ⟨mt (h.note i lo).mpr no,tail⟩
      | some j =>
        rw [eq] at tail
        exact ⟨mem_insert_of_mem (show j ∈ pathV l ∧ j ∈ A from tail).1,
          (show j ∈ pathV l ∧ j ∈ A from tail).2⟩

theorem pick_path (table : Stored g n E s) (h : Selected g E n z A B)
    (str : Strand g.joins i l j) (nd : (verts l).Nodup) (sub : pathE l ⊆ E)
    (endA : j ∈ A) (free : Disjoint (pathV l) B) :
    ∃ A' B', Selected g E n (path n s z l) A' B' ∧ A ⊆ A' ∧ B ⊆ B' ∧
      A' ∪ B' ⊆ pathV l ∪ (A∪B) ∧ Covered g A' (pathE l) := by
  induction str generalizing z A B with
  | nil =>
    exact ⟨A,B,h,Subset.rfl,Subset.rfl,subset_union_right,by simp [Covered,pathE,ids]⟩
  | @cons i e k j l a str ih =>
    rw [pathV,verts_cons,List.toFinset_cons] at free ⊢
    rw [pathE,ids_cons,List.toFinset_cons] at sub ⊢
    obtain ⟨ni,f⟩ := disjoint_insert_left.mp free
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have next : k ∈ (verts l).toFinset ∨ k ∈ A := str.start.imp List.mem_toFinset.mpr
      (fun eq : k = j => eq.symm ▸ endA)
    have nk := next.elim (fun hk => disjoint_left.mp f hk) (fun hk => disjoint_left.mp h.apart hk)
    have he := sub (mem_insert_self ..)
    obtain ⟨X,Y,sel,ca,cb,da,db,cov⟩ := h.next table.toFit he a ni nk
    have sy : Disjoint (pathV l) Y :=
      Disjoint.mono_right db (disjoint_insert_right.mpr ⟨fun t => fresh (List.mem_toFinset.mp t),f⟩)
    obtain ⟨A',B',out,ax,by',bd,hc⟩ := ih sel nd ((subset_insert ..).trans sub) (ca endA) sy
    have eq : path n s z ((i,e)::l) = path n s (claim n z i e k) l := by
      rw [path,List.foldl_cons,table.get he,other_eq a]; rfl
    rw [eq]
    refine ⟨_,_,out,ca.trans ax,cb.trans by',bd.trans ?_,?_⟩
    · intro u hu
      rcases mem_union.mp hu with ht|hm
      · exact mem_union_left _ (mem_insert_of_mem ht)
      rcases mem_union.mp hm with hx|hy
      · rcases mem_insert.mp (da hx) with rfl|ha
        · exact next.elim (fun t => mem_union_left _ (mem_insert_of_mem t))
            (fun t => mem_union_right _ (mem_union_left _ t))
        exact mem_union_right _ (mem_union_left _ ha)
      · rcases mem_insert.mp (db hy) with rfl|hb
        · exact mem_union_left _ (mem_insert_self ..)
        exact mem_union_right _ (mem_union_right _ hb)
    · rw [←singleton_union]
      exact (cov.mono ax).union hc

theorem pick_ring (table : Stored g n E s) (h : Selected g E n z A B)
    (cycle : Ring g.joins (pathV l) l) (sub : pathE l ⊆ E)
    (ha : i ∈ pathV l) (ia : i ∈ A) (free : Disjoint (pathV l) B) :
    ∃ A' B', Selected g E n (path n s z (turn i l)) A' B' ∧ A ⊆ A' ∧ B ⊆ B' ∧
      A' ∪ B' ⊆ pathV l ∪ (A∪B) ∧ Covered g A' (pathE l) := by
  obtain ⟨e,k,eq,r,p⟩ := cycle.turn ha
  obtain ⟨a,t⟩ := r.closed
  have hEq := t.head.1
  subst a
  have v : pathV ((i,e)::k) = pathV l := r.covers
  have u : pathE ((i,e)::k) = pathE l := by
    ext u; rw [pathE,pathE,List.mem_toFinset,List.mem_toFinset]
    exact (p.map Prod.snd).symm.mem_iff
  rw [eq]
  have out := pick_path table h t r.once (u ▸ sub) ia (v ▸ free)
  rwa [v,u] at out

end
end GM.Peel
