import GMP.Locality.Change

/-!
# Families attaining the bound on fully specified edges

At arbitrary m and any choice J of selected labels, prescribe
disjoint two-edge paths for J and one loop per remaining label.
Regardless of the other edges, J is the unique maximum. This fixes
exactly m + |J| complete edges, or 2m + 2|J| endpoint positions.
-/

namespace GMP.Execution.Locality.Sharp

open Finset Instance

variable {m : ℕ}

def center (p : Fin m) : Fin (3*m+3) := ⟨3*p.val+1,by omega⟩

def leaf (e : Fin m × Bool) : Fin (3*m+3) :=
  ⟨3*e.1.val + if e.2 then 2 else 0,by split <;> omega⟩

def exampleGraph (J : Finset (Fin m)) : Instance (Fin (3*m+3)) (Fin m) :=
  ⟨fun e => (center e.1,if e.1 ∈ J then leaf e else center e.1)⟩

def fixed (J : Finset (Fin m)) : Finset (Fin m × Bool) :=
  (J ×ˢ univ) ∪ ((univ \ J) ×ˢ {false})

theorem count (J : Finset (Fin m)) : 2*(fixed J).card = 2*m+2*J.card := by
  have apart : Disjoint (J ×ˢ (univ : Finset Bool)) ((univ \ J) ×ˢ {false}) := by
    rw [disjoint_left]
    intro e a b
    exact (mem_sdiff.mp (mem_product.mp b).1).2 (mem_product.mp a).1
  rw [fixed,card_union_of_disjoint apart]
  have atMost := card_le_univ J
  simp only [Fintype.card_fin] at atMost
  have pieces := card_sdiff_add_card_eq_card (subset_univ J)
  simp only [card_univ,Fintype.card_fin] at pieces
  simp
  omega

theorem room (J : Finset (Fin m)) : 2*J.card+3 ≤ 3*m+3 := by
  have atMost := card_le_univ J
  simp only [Fintype.card_fin] at atMost
  omega

variable {J K : Finset (Fin m)} {H : Instance (Fin (3*m+3)) (Fin m)}

private theorem feasible
    (agree : ∀ e ∈ fixed J, H.edge e = (exampleGraph J).edge e) : H.Feasible J := by
  intro T sub hT
  obtain ⟨e,he⟩ := hT
  have ne (p : Fin m) : center p ≠ leaf e := by
    intro same
    have bad := congrArg Fin.val same
    simp only [center,leaf] at bad
    split at bad <;> omega
  have inj (x : Fin m × Bool) : leaf x = leaf e ↔ x = e := by
    rcases x with ⟨p,b⟩
    rcases e with ⟨q,c⟩
    cases b <;> cases c <;> simp [leaf,Fin.ext_iff] <;> omega
  refine ⟨leaf e,?_⟩
  unfold degree
  refine Eq.trans (b := ∑ x ∈ T, if x = e then (1:ℕ) else 0) ?_ (by simp [he])
  apply sum_congr rfl
  intro x hx
  have selected : x.1 ∈ J := by
    have mem := sub hx
    simpa [positions] using mem
  have prescribed : x ∈ fixed J := mem_union_left _ (mem_product.mpr ⟨selected,mem_univ _⟩)
  simp [endsAt,agree x prescribed,exampleGraph,selected,ne,inj]

theorem subset
    (agree : ∀ e ∈ fixed J, H.edge e = (exampleGraph J).edge e)
    (ok : H.Feasible K) : K ⊆ J := by
  intro p member
  by_contra miss
  have locked : (p,false) ∈ fixed J := by simp [fixed,miss]
  have source : (p,false) ∈ positions K := by simp [positions,member]
  obtain ⟨x,hx⟩ := ok {(p,false)} (singleton_subset_iff.mpr source) (singleton_nonempty _)
  simp only [degree,sum_singleton,agree _ locked,exampleGraph,ite_eq_right miss,endsAt] at hx
  split at hx <;> omega

theorem optimum
    (agree : ∀ e ∈ fixed J, H.edge e = (exampleGraph J).edge e) :
    H.Maximum J :=
  ⟨feasible agree,fun _ ok => card_le_card (subset agree ok)⟩

end GMP.Execution.Locality.Sharp
