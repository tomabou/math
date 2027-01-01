import FastLDMI.Blocking.Territory

/-!
The actual positions of a shell, before and after suppressing empty
children. At a proper shell there is one extra position. At the root
the extra positions are just the requested terminals.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


def dais (H : Finset (V T I R)) (t : Finset T) :=
  starts H t ∪ H.filter (fun x => guardOf x ∉ H)

def engaged (F : Frozen T I R K) (P : Finset (Finset (V T I R))) (H : Finset (V T I R))
    (s : Finset I) := (present F P H s).filter (fun x => leftOf x ∈ H)

def doublet (x : V T I R) : Finset (V T I R) := {x,leftOf x}

def arena (H : Finset (V T I R)) (t : Finset T) (U : Finset (V T I R)) :=
  dais H t ∪ U.biUnion doublet

@[simp] theorem engaged_mem : x ∈ engaged F P H s ↔ x ∈ present F P H s ∧ leftOf x ∈ H :=
  mem_filter

theorem doublet_mem : x ∈ doublet y ↔ x = y ∨ x = leftOf y := by simp [doublet]

theorem doublet_disjoint (u : Right x) (v : Right y) (ne : x ≠ y) :
    Disjoint (doublet x) (doublet y) := by
  rw [disjoint_left]
  intro i a b
  rcases doublet_mem.mp a with rfl|rfl <;> rcases doublet_mem.mp b with b|b
  · exact ne b
  · exact v.apart u b.symm
  · exact u.apart v b
  exact ne (u.inj v b)

theorem arena_insert (x : V T I R) (H U : Finset (V T I R)) (t : Finset T) :
    arena H t (insert x U) = doublet x ∪ arena H t U := by
  ext i
  simp only [arena,mem_union,mem_biUnion,exists_mem_insert]
  tauto

theorem arena_mono {U W : Finset (V T I R)} (h : U ⊆ W) :
    arena H t U ⊆ arena H t W := union_subset_union Subset.rfl (biUnion_subset_biUnion_of_subset_left doublet h)

theorem dais_mem : x ∈ dais H t ↔
    x ∈ H ∧ ((∃ u ∈ t, root u = x) ∨ guardOf x ∉ H) := by
  simp only [dais,starts,mem_union,mem_inter,mem_image,mem_filter,and_or_left]

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}


theorem root_dais (t : Finset T) : dais (univ : Finset (V T I R)) t = t.image root := by
  ext i
  simp [dais_mem]

theorem split_dais (f : Focus M F d P H) (h : ExistsCut F H) (u : splits H a)
    (t : Finset T) : dais H t = {tip a} := by
  ext x
  rw [dais_mem,mem_singleton]
  have b := h.proper f.valid
  refine ⟨fun r => ?_, by rintro rfl; exact ⟨u.1,.inr u.2⟩⟩
  rcases r with ⟨m,⟨i,_,rfl⟩|e⟩
  · exact False.elim (b.no_root _ m)
  exact (split_eq b u _ m).mp e

theorem Focus.on_dais (f : Focus M F d P H) (m : x ∈ dais H t) :
    x ∈ floorSet F P H t s := by
  rcases f.node with h|rfl
  · obtain ⟨a,k,w⟩ := h.branch f.valid.dual.proper
    rw [split_dais f h w,mem_singleton] at m
    subst x
    exact floor_mem.mpr ⟨mem_tip.mpr k,f.split_awake w,w.1⟩
  rw [root_dais] at m
  obtain ⟨i,b,rfl⟩ := mem_image.mp m
  exact floor_mem.mpr ⟨mem_root.mpr b,fun C n => (f.proper n).no_root _,mem_univ _⟩

theorem Focus.alone (f : Focus M F d P H) (m : x ∈ blocks F P H) :
    x ∈ dais H t ↔ leftOf x ∉ H := by
  obtain ⟨h,r,_,_⟩ := blocks_mem.mp m
  rw [dais_mem,and_iff_right h]
  rcases r.elim with ⟨i,rfl⟩|⟨j,rfl⟩
  · have k := (f.node.real f.valid _).mpr h
    simp [root,snd,fst,leftOf,guardOf] at h k ⊢
    tauto
  simp [root,tip,bud,leftOf,guardOf]

theorem Focus.not_mate (_f : Focus M F d P H) (m : x ∈ blocks F P H) :
    leftOf x ∉ dais H t := by
  obtain ⟨h,r,_,_⟩ := blocks_mem.mp m
  obtain ⟨i,rfl⟩ := r
  simp [dais_mem,root,leftOf,guardOf]

theorem Focus.unpaired (f : Focus M F d P H) (m : x ∈ blocks F P H)
    (u : leftOf x ∉ H) : Aux x := by
  rcases (blocks_mem.mp m).2.1.elim with ⟨i,rfl⟩|q
  · exact False.elim (u ((f.node.real f.valid _).mpr (blocks_mem.mp m).1))
  exact q

theorem Focus.source (f : Focus M F d P H) (h : ExistsCut F H) (u : splits H a) :
    tip a ∈ present F P H s := by
  obtain ⟨m,w,z⟩ := floor_mem.mp (f.on_dais (s := s) (t := ∅)
    (show tip a ∈ dais H ∅ by rw [split_dais f h u]; simp))
  exact present_mem.mpr ⟨z,⟨_,rfl⟩,m,w⟩

theorem Focus.unused (f : Focus M F d P H) (m : x ∈ engaged F P H s) :
    Disjoint (doublet x) (dais H t) := by
  obtain ⟨u,v⟩ := engaged_mem.mp m
  have r := present_sub _ _ _ _ u
  refine disjoint_left.mpr ?_
  intro i a b
  rcases doublet_mem.mp a with rfl|rfl
  · exact (f.alone r).mp b v
  exact f.not_mate r b

theorem Focus.free (f : Focus M F d P H) {U : Finset (V T I R)}
    (m : x ∈ engaged F P H s) (u : U ⊆ engaged F P H s) (n : x ∉ U) :
    Disjoint (doublet x) (arena H t U) := by
  rw [arena,disjoint_union_right]
  refine ⟨f.unused m,disjoint_left.mpr ?_⟩
  intro i b c
  obtain ⟨j,h,g⟩ := mem_biUnion.mp c
  exact disjoint_left.mp (doublet_disjoint
    (present_mem.mp (engaged_mem.mp m).1).2.1
    (present_mem.mp (engaged_mem.mp (u h)).1).2.1
    (ne_of_mem_of_not_mem h n).symm) b g

theorem Focus.mate_mem (f : Focus M F d P H) (m : x ∈ engaged F P H s) :
    leftOf x ∈ floorSet F P H t s := by
  obtain ⟨⟨h,r,b,a⟩,v⟩ := (and_congr_left' present_mem).mp (engaged_mem.mp m)
  rw [floor_mem]
  refine ⟨?_,?_,v⟩
  · rcases r.elim with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact mem_fst.mpr (mem_snd.mp b)
    exact mem_bud.mpr (mem_tip.mp b)
  rcases r.elim with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact (f.real _).mpr a
  exact a

theorem Focus.floor (f : Focus M F d P H) (t : Finset T) (s : Finset I) :
    floorSet F P H t s = arena H t (engaged F P H s) := by
  ext x
  rw [arena,mem_union,mem_biUnion]
  refine ⟨fun q => ?_,?_⟩
  · obtain ⟨m,a,h⟩ := floor_mem.mp q
    have right (r : Right x) (u : x ∈ slots ∅ s F.used) :
        x ∈ dais H t ∨ ∃ y ∈ engaged F P H s, x ∈ doublet y := by
      have g : x ∈ present F P H s := present_mem.mpr ⟨h,r,u,a⟩
      by_cases e : leftOf x ∈ H
      · exact .inr ⟨x,engaged_mem.mpr ⟨g,e⟩,doublet_mem.mpr (.inl rfl)⟩
      exact .inl ((f.alone (present_sub _ _ _ _ g)).mpr e)
    rcases x with z|((i|j)|(i|j))
    · exact .inl (dais_mem.mpr ⟨h,.inl ⟨z,mem_root.mp m,rfl⟩⟩)
    · have g : snd i ∈ present F P H s := present_mem.mpr
        ⟨(f.node.real f.valid _).mp h,⟨_,rfl⟩,mem_snd.mpr (mem_fst.mp m),(f.real _).mp a⟩
      exact .inr ⟨snd i,engaged_mem.mpr ⟨g,h⟩,doublet_mem.mpr (.inr rfl)⟩
    · have g : tip j ∈ present F P H s := present_mem.mpr
        ⟨f.node.bud_tip f.valid _ h,⟨_,rfl⟩,mem_tip.mpr (mem_bud.mp m),a⟩
      exact .inr ⟨tip j,engaged_mem.mpr ⟨g,h⟩,doublet_mem.mpr (.inr rfl)⟩
    · exact right ⟨_,rfl⟩ (mem_snd.mpr (mem_snd.mp m))
    exact right ⟨_,rfl⟩ (mem_tip.mpr (mem_tip.mp m))
  rintro (a|⟨j,m,w⟩)
  · exact f.on_dais a
  rcases doublet_mem.mp w with rfl|rfl
  · exact floor_present (engaged_mem.mp m).1
  exact f.mate_mem m

theorem Focus.isolate (f : Focus M F d P H) (h : ExistsCut F H) (u : splits H a)
    (s : Finset I) :
    present F P H s = insert (tip a) (engaged F P H s) := by
  ext x
  simp only [mem_insert,engaged_mem]
  have g : x = tip a → x ∈ present F P H s := fun e => e.symm ▸ f.source h u
  by_cases m : x ∈ present F P H s
  · have b := f.alone (t := ∅) (present_sub _ _ _ _ m)
    rw [split_dais f h u,mem_singleton] at b
    tauto
  tauto

end
end FastLDMI.Blocking.Regions
