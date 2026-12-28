import GMP.Time.Search.AtlasTrace

/-!
# Counting repeated marks and selecting the least owner
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

def item (a : Four) (t : ℕ) : ℕ :=
  if t = 0 then a.1 else if t = 1 then a.2.1 else if t = 2 then a.2.2.1 else a.2.2.2

def flags (s : Store) (p : Tree) (a : Four) (i : ℕ) :=
  mapFour (Parcel.bit s (p.shape i)) a

def total (a : Four) := a.1 + a.2.1 + a.2.2.1 + a.2.2.2

def least (a : Four) :=
  if a.1 = 1 then 0 else if a.2.1 = 1 then 1 else if a.2.2.1 = 1 then 2 else 3

def score (s : Store) (p : Tree) (a : Four) (i : ℕ) : Cliff.Score :=
  if i = 0 then (5,4) else (total (flags s p a i),least (flags s p a i))

def noted (s : Store) (p : Tree) (a : Four) (i t : ℕ) :=
  regionAt s p i (item a t)

def marked (s : Store) (p : Tree) (a : Four) (i : ℕ) :=
  ∃ t < 4, noted s p a i t

def contained (N : ℕ) (a : Four) := ∀ t < 4, Valid N (item a t)

variable {a b : Four} {t : ℕ}

theorem item_map (f : ℕ → ℕ) (a : Four) (t : ℕ) :
    item (mapFour f a) t = f (item a t) := by
  unfold item mapFour
  split_ifs <;> rfl

theorem item_listed (a : Four) (t : ℕ) : listed a (item a t) := by
  unfold item listed
  split_ifs <;> simp

theorem list_item (v : listed a e) : ∃ t < 4, item a t = e := by
  rcases v with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  exact ⟨3,by decide,rfl⟩

theorem tested : item (flags s p a i) t = 1 ↔ noted s p a i t := by
  rw [flags,item_map,Parcel.bit_one]
  rfl

theorem binary (s : Store) (p : Tree) (a : Four) (i t : ℕ) :
    item (flags s p a i) t ≤ 1 := by
  rw [flags,item_map]
  exact Parcel.bit_bound ..

theorem bounds (m : marked s p a i) :
    1 ≤ total (flags s p a i) ∧ total (flags s p a i) ≤ 4 := by
  obtain ⟨j,_,h⟩ := m
  have v := tested.mpr h
  have h₀ := binary s p a i 0
  have h₁ := binary s p a i 1
  have h₂ := binary s p a i 2
  have h₃ := binary s p a i 3
  simp [item] at h₀ h₁ h₂ h₃
  unfold total
  unfold item at v
  split_ifs at v <;> omega

theorem leader (m : marked s p a i) :
    least (flags s p a i) < 4 ∧ noted s p a i (least (flags s p a i)) := by
  obtain ⟨j,_,h⟩ := m
  have w := tested.mpr h
  rw [← tested]
  generalize flags s p a i = x at w ⊢
  unfold least
  split_ifs <;> simp [item] <;> try assumption
  unfold item at w
  split_ifs at w <;> omega

end GMP.Search.Atlas

