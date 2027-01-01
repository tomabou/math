import FastLDMI.Blocking.Deck

/-! Enumeration for all local slots. The only unique keys are an
origin or an entrance level, independent of payload equality. -/
namespace FastLDMI.Blocking

open LDMI Finset Layers
noncomputable section
open scoped Classical

variable {V E U : Type} 
    {c x : V} {i j : U} {k a : ℕ} {e : Option E}
    {S B : Finset V} {n : V → ℕ} {L : V → List (ℕ × E)}

namespace Deck

variable {Z : List (Slot V E)} {p : Slot V E} {a₀ b₀ : List V}


def keys : Slot V E → Bool
  | (_, .out _ _) => false
  | _ => true

def starts (ss : List V) : List (Slot V E) :=
  ss.map fun c => (c,.source)

def entry (n : V → ℕ) (c : V) : List (Slot V E) :=
  (List.range (n c)).map fun k => (c,.step k)

def dummies (n : V → ℕ) (c : V) : List (Slot V E) :=
  (List.range (n c)).map fun k => (c,.out k none)

def exits (L : V → List (ℕ × E)) (c : V) : List (Slot V E) :=
  (L c).map fun t => (c,.out (t.1-1) (some t.2))

def plate (ss bb : List V) (n : V → ℕ) (L : V → List (ℕ × E)) :=
  (starts ss ++ bb.flatMap (entry n)) ++
  (bb.flatMap (dummies n) ++ bb.flatMap (exits L))

theorem plate_size (ss bb : List V) (n : V → ℕ) (L : V → List (ℕ × E)) :
    (plate ss bb n L).length =
    ss.length + (bb.map n).sum + ((bb.map n).sum + (bb.map fun c => (L c).length).sum) := by
  simp [plate,starts,entry,dummies,exits,List.length_flatMap,add_assoc]

theorem front_keys (ss bb : List V) (n : V → ℕ) (L : V → List (ℕ × E)) :
    (plate ss bb n L).filter keys = starts ss ++ bb.flatMap (entry n) := by
  rw [plate,List.filter_append]
  have a : ∀ i ∈ (starts ss ++ bb.flatMap (entry n) : List (Slot V E)), keys i = true := by
    intro i m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  have b : ∀ i ∈ bb.flatMap (dummies n) ++ bb.flatMap (exits L), keys i = false := by
    intro i m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  rw [List.filter_eq_self.mpr a,List.filter_eq_nil_iff.mpr (by simpa using b),List.append_nil]

theorem one_key (s : a₀.Nodup) (b : b₀.Nodup) (n : V → ℕ) (L : V → List (ℕ × E)) :
    ((plate a₀ b₀ n L).filter keys).Nodup := by
  rw [front_keys]
  apply List.Nodup.append
  · exact s.map (by intro i j e; exact (Prod.mk.inj e).1)
  · rw [List.nodup_flatMap]
    refine ⟨fun _ _ => List.nodup_range.map ?_, b.pairwise_of_forall_ne ?_⟩
    · intro i j e; exact Role.step.inj (Prod.mk.inj e).2
    intro i _ j _ ne p x y
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
    obtain ⟨_,_,e⟩ := List.mem_map.mp y
    exact ne (Prod.mk.inj e).1.symm
  intro i x y
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
  obtain ⟨_,_,w⟩ := List.mem_flatMap.mp y
  obtain ⟨_,_,e⟩ := List.mem_map.mp w
  cases (Prod.mk.inj e).2

theorem unique_key (d : (Z.filter keys).Nodup) (p : Slot V E) (u : keys p)
    {i j : ℕ} (a : Z[i]? = some p) (b : Z[j]? = some p) : i = j := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_filter,List.pairwise_iff_getElem] at d
  obtain ⟨m,h⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨n,e⟩ := List.getElem?_eq_some_iff.mp b
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (d i j m n l (h.symm ▸ u) (e.symm ▸ u) (h.trans e.symm))
  · exact l
  exact False.elim (d j i n m l (e.symm ▸ u) (h.symm ▸ u) (e.trans h.symm))

structure Setup (S B : Finset V) (n : V → ℕ) (L : V → List (ℕ × E))
    (ss bb : List V) : Prop where
  src : ∀ c, c ∈ ss ↔ c ∈ S
  block : ∀ c, c ∈ bb ↔ c ∈ B
  uniqueS : ss.Nodup
  uniqueB : bb.Nodup
  bound : ∀ c ∈ B, ∀ t ∈ L c, 0 < t.1 ∧ t.1 ≤ n c

namespace Setup

variable (s : Setup S B n L a₀ b₀)
include s

theorem source : (c,Role.source) ∈ plate a₀ b₀ n L ↔ c ∈ S := by
  simp [plate,starts,entry,dummies,exits,s.src]

theorem step : (c,Role.step k) ∈ plate a₀ b₀ n L ↔ c ∈ B ∧ k < n c := by
  simp [plate,starts,entry,dummies,exits,s.block]

theorem leave : (c,Role.out k e) ∈ plate a₀ b₀ n L ↔
    c ∈ B ∧ k < n c ∧ (e = none ∨ ∃ z, e = some z ∧ (k+1,z) ∈ L c) := by
  simp only [plate,List.mem_append,starts,entry,dummies,exits,List.mem_map,
    List.mem_flatMap,List.mem_range,s.block,Prod.mk.injEq,Role.out.injEq,
    reduceCtorEq,and_false,exists_false,false_or]
  constructor
  · rintro (⟨c,m,t,l,rfl,rfl,rfl⟩|⟨c,m,⟨d,w⟩,l,rfl,rfl,rfl⟩)
    · exact ⟨m,l,.inl rfl⟩
    obtain ⟨p,b⟩ := s.bound _ m _ l
    change 0 < d at p
    change d ≤ n _ at b
    dsimp only
    exact ⟨m,by omega,.inr ⟨_,rfl,by rw [Nat.sub_add_cancel p]; exact l⟩⟩
  rintro ⟨m,u,rfl|⟨w,rfl,t⟩⟩
  · exact .inl ⟨_,m,_,u,rfl,rfl,rfl⟩
  exact .inr ⟨_,m,_,t,rfl,rfl,rfl⟩

end Setup

end Deck
end
end FastLDMI.Blocking
