import GeneralMatching.Forest.Strand

/-! 指定点で切り、そこから偶数番目の辺を採用する。 -/
namespace GM
open Finset

def splitStep (i : ℕ) (p : Port) (z : Ports × Ports) : Ports × Ports :=
  if p.1 = i then ([],p::z.1) else (p::z.1,z.2)

def splitAt (i : ℕ) (l : Ports) := l.foldr (splitStep i) ([],[])
def turn (i : ℕ) (l : Ports) := (splitAt i l).2 ++ (splitAt i l).1

def alternate (l : Ports) :=
  l.foldr (fun p z => (p.2 :: z.2,z.1)) (([],[]) : List ℕ × List ℕ)

def around (i : ℕ) (l : Ports) := (alternate (turn i l)).2

variable {P : Steps} {g : Ends} {l k : Ports} {S : Nodes} {i j a b e : ℕ}

theorem splitAt_empty (h : i ∉ verts l) : splitAt i l = (l,[]) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,e⟩ := p
    simp only [verts_cons,List.mem_cons,not_or] at h
    change splitStep i (a,e) (splitAt i l) = _
    rw [ih h.2]; simp [splitStep,Ne.symm h.1]

theorem splitAt_hit (h : i ∉ verts l) (t : i ∉ verts k) :
    splitAt i (l++(i,e)::k) = (l,(i,e)::k) := by
  induction l with
  | nil =>
    change splitStep i (i,e) (splitAt i k) = _
    rw [splitAt_empty t]; simp [splitStep]
  | cons p l ih =>
    obtain ⟨a,d⟩ := p
    simp only [verts_cons,List.mem_cons,not_or] at h
    change splitStep i (a,d) (splitAt i (l++(i,e)::k)) = _
    rw [ih h.2]; simp [splitStep,Ne.symm h.1]

theorem splitAt_spec (h : (verts l).Nodup) (hi : i ∈ verts l) :
    ∃ v e w, l = v++(i,e)::w ∧ splitAt i l = (v,(i,e)::w) := by
  obtain ⟨⟨_,e⟩,hm,rfl⟩ := List.mem_map.mp hi
  obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp hm
  rw [verts_append,verts_cons] at h
  obtain ⟨_,h1,h2⟩ := List.nodup_append.mp h
  exact ⟨v,e,w,rfl,splitAt_hit (fun t => h2 _ t _ List.mem_cons_self rfl)
    (List.nodup_cons.mp h1).1⟩

theorem Ring.turn (h : Ring P S l) (hi : i ∈ S) :
    ∃ e k, GM.turn i l = (i,e)::k ∧ Ring P S ((i,e)::k) ∧ l.Perm ((i,e)::k) := by
  obtain ⟨v,e,w,rfl,eq⟩ := splitAt_spec h.once (h.mem.mpr hi)
  exact ⟨e,w++v,by rw [GM.turn,eq]; rfl,h.rotate,List.perm_append_comm⟩

@[simp] theorem alternate_cons (i e : ℕ) (l : Ports) :
    alternate ((i,e)::l) = (e::(alternate l).2,(alternate l).1) := rfl

theorem alternate_sub (l : Ports) :
    (alternate l).1 ⊆ ids l ∧ (alternate l).2 ⊆ ids l := by
  induction l with
  | nil => exact ⟨List.Subset.refl _,List.Subset.refl _⟩
  | cons p l ih =>
    obtain ⟨a,e⟩ := p
    exact ⟨List.cons_subset_cons _ ih.2,ih.1.trans (List.subset_cons_of_subset _ (List.Subset.refl _))⟩

theorem Strand.pairs (h : Strand g.joins i l j) (nd : (verts l).Nodup)
    (par : l.length % 2 = 0) :
    Pairs g (alternate l).1 (verts l).toFinset := by
  induction l using List.twoStepInduction generalizing i with
  | nil => exact Pairs.nil _
  | singleton => simp at par
  | cons_cons p q l ih =>
    obtain ⟨a,e⟩ := p
    obtain ⟨b,d⟩ := q
    obtain ⟨rfl,t,hp,hq⟩ := h.head
    obtain ⟨rfl,u,_,ht⟩ := hq.head
    simp only [List.length_cons] at par
    simp only [verts_cons,List.nodup_cons,List.mem_cons,not_or] at nd
    have tail := ih ht nd.2.2 (by omega)
    have left := Pairs.single hp nd.1.1
    have dis : Disjoint ({i,t} : Nodes) (verts l).toFinset := by
      simp [nd.1.2,nd.2.1]
    simpa only [alternate_cons,List.singleton_append,verts_cons,List.toFinset_cons,
      insert_union,singleton_union] using left.append tail dis

theorem Ring.pairs (h : Ring g.joins S l) (hi : i ∈ S) :
    Pairs g (around i l) (S.erase i) ∧ around i l ⊆ ids l := by
  obtain ⟨e,k,eq,rh,p⟩ := h.turn hi
  obtain ⟨j,_,t,_,_⟩ := rh.uncons
  have nd := List.nodup_cons.mp rh.once
  rw [around,eq]
  refine ⟨?_,(alternate_sub _).2.trans (p.map Prod.snd).symm.subset⟩
  rw [←rh.covers,verts_cons,List.toFinset_cons,erase_insert (show i ∉ (verts k).toFinset from fun hv => nd.1 (List.mem_toFinset.mp hv))]
  exact t.pairs nd.2 (by have o := rh.odd; simp only [List.length_cons] at o; omega)

end GM
