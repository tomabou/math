import GMP.Queries.Pool.Storage

/-!
# Correctness of random access and prefix iteration
-/

namespace GMP.Queries.Pool

open GMP.Cost GMP.Structures Keys.Index

variable {A : Type} {M i j : ℕ} {s : Multiset (Row A)} {x : A} {v : Data A}

theorem fetch_cost (b : A) (v : Data A) (i : ℕ) : (fetch b (v,i)).2 = 6 := rfl

theorem at_cost (b : A) (v : Data A) (i : ℕ) : (atPos b (v,i)).2 = 4 := rfl

theorem Valid.fetch (a : Valid M v s) (hi : i < M) (b : A) :
    (Pool.fetch b (v,i)).1 = (true,x) ↔ (i,x) ∈ s := by
  obtain ⟨σ,bound,layout⟩ := a.slots.order
  change (decide (Rings.atIndex v.1.2.2 i < v.1.1),v.2[i]?.getD b) = (true,x) ↔ _
  rw [bound.right.2 _ hi,a.slots.card,Prod.mk.injEq,decide_eq_true_eq,← layout]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨⟨j,y⟩,m,g⟩ := Multiset.mem_map.mp h
    change j = i at g
    subst j
    have val : v.2[i]? = some y := a.data _ m
    rw [val,Option.getD_some] at e
    exact e ▸ m
  · intro e
    have val : v.2[i]? = some x := a.data _ e
    exact ⟨Multiset.mem_map.mpr ⟨_,e,rfl⟩,by rw [val]; rfl⟩

def list (b : A) (v : Data A) := (List.range v.1.1).map fun i => (atPos b (v,i)).1

theorem Valid.atPos (a : Valid M v s) (hi : i < v.1.1) (b : A) :
    (Pool.atPos b (v,i)).1 ∈ s := by
  obtain ⟨σ,bound,layout⟩ := a.slots.order
  have h : σ i ∈ s.map Prod.fst := by
    rw [layout,Equiv.symm_apply_apply,← a.slots.card]; exact hi
  obtain ⟨⟨j,x⟩,m,g⟩ := Multiset.mem_map.mp h
  change j = σ i at g
  subst j
  change (Rings.atIndex v.1.2.1 i,v.2[Rings.atIndex v.1.2.1 i]?.getD b) ∈ s
  rw [bound.left.2 _ (Nat.lt_of_lt_of_le hi a.slots.bound)]
  have val : v.2[σ i]? = some x := a.data _ m
  rw [val]
  exact m

theorem Valid.list (a : Valid M v s) (l : Legal M s) (b : A) :
    (Pool.list b v : Multiset (Row A)) = s := by
  obtain ⟨σ,bound,layout⟩ := a.slots.order
  have name (i : ℕ) (hi : i < v.1.1) : (Pool.atPos b (v,i)).1.1 = σ i :=
    bound.left.2 _ (Nat.lt_of_lt_of_le hi a.slots.bound)
  have nd : (Pool.list b v).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj eq
    have e := congrArg Prod.fst eq
    rw [name i (List.mem_range.mp hi),name j (List.mem_range.mp hj)] at e
    exact σ.injective e
  apply (Multiset.Nodup.ext (Multiset.coe_nodup.mpr nd)
    (Multiset.Nodup.of_map _ l.distinct)).mpr
  rintro ⟨i,x⟩
  rw [Multiset.mem_coe,Pool.list,List.mem_map]
  constructor
  · rintro ⟨j,hj,e⟩
    exact e ▸ a.atPos (List.mem_range.mp hj) b
  · intro m
    have hi : σ.symm i < v.1.1 := by
      rw [a.slots.card,← layout]
      exact Multiset.mem_map.mpr ⟨_,m,rfl⟩
    refine ⟨_,List.mem_range.mpr hi,?_⟩
    have q : Rings.atIndex v.1.2.1 (σ.symm i) = i :=
      (name _ hi).trans (σ.apply_symm_apply _)
    have val : v.2[i]? = some x := a.data _ m
    change (Rings.atIndex v.1.2.1 (σ.symm i),v.2[Rings.atIndex v.1.2.1 (σ.symm i)]?.getD b) = _
    rw [q,val]
    rfl

end GMP.Queries.Pool
