import NR53.ApplyMove

/-! Parity on paths. A site is incident with an odd number of edge
crossings precisely when it is one of two distinct endpoints.
This also suffices to justify skipping an empty degree-two site. -/
set_option autoImplicit false
namespace NR53.Locations
open Finset
variable {r v e : ℕ} {G : Locations r e v} {D : Prices r e}
  {S : Selection r} {k : Fin v} {u : Fin v → ℕ}

def sep (D : Prices r e) (x y : Fin r) (i : Fin e) :=
  ¬ (x ∈ D.side i ↔ y ∈ D.side i)
instance (D : Prices r e) (x y : Fin r) : DecidablePred (sep D x y) :=
  fun i => by unfold sep; infer_instance

def crossings (G : Locations r e v) (D : Prices r e) (x y : Fin r) (k : Fin v) :=
  ((G.star k).filter (sep D x y)).card

def endpointAt (G : Locations r e v) (x : Fin r) (k : Fin v) : ℤ :=
  if G.site x = k then 1 else 0

def Paths (G : Locations r e v) (D : Prices r e) :=
  ∀ x y k, Even ((G.crossings D x y k : ℤ) - (G.endpointAt x k + G.endpointAt y k))

theorem metric_change (legal : G.Legal D u) (x y : Fin r) :
    D.dist x y - (G.move D u).dist x y =
    ∑ k, (G.crossings D x y k:ℤ) * u k := by
  have split (i : Fin e) :
      (if (x ∈ D.side i ↔ y ∈ D.side i) then 0 else (D.len i:ℤ)) -
      (if (x ∈ D.side i ↔ y ∈ D.side i) then 0 else ((D.len i - G.drop u i:ℕ):ℤ)) =
      ∑ k, if sep D x y i then (G.toll u k i:ℤ) else 0 := by
    by_cases h : x ∈ D.side i ↔ y ∈ D.side i
    · simp [sep,h]
    · rw [Nat.cast_sub (legal i)]
      simp [sep,h,drop]
  rw [Prices.edge,Prices.edge,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl (fun i _ => split i)) ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ i ∈ G.star k, if sep D x y i then (u k:ℤ) else 0 := by
      conv_rhs => rw [← univ_inter (G.star k),← filter_mem_eq_inter,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases a : i ∈ G.star k <;> simp [toll,a]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem preserve (paths : G.Paths D) (h : Coherent D S) (legal : G.Legal D u) :
    Coherent (G.move D u) S := by
  intro x hx y hy
  have tot : Even (∑ k, ((G.crossings D x y k:ℤ) -
      (G.endpointAt x k + G.endpointAt y k))*u k) := by
    apply even_sum
    exact fun k _ => (paths x y k).mul_right _
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
    endpointAt,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] at tot
  rw [← metric_change legal] at tot
  have ok := h x hx y hy
  dsimp only [move] at *
  rw [even_iff_two_dvd] at tot ok ⊢
  omega

theorem Paths.parallel (paths : G.Paths D) {i j : Fin e} (diff : i ≠ j)
    (edges : G.star k = {i,j}) {x y : Fin r} (hx : G.site x ≠ k) (hy : G.site y ≠ k) :
    sep D x y i ↔ sep D x y j := by
  have t := paths x y k
  rw [crossings,edges,card_filter,
    sum_insert (show i ∉ ({j} : Selection e) by simpa using diff),sum_singleton,
    endpointAt,endpointAt,ite_eq_right hx,ite_eq_right hy,even_iff_two_dvd] at t
  by_cases a : sep D x y i <;> by_cases b : sep D x y j <;> simp [a,b] at t ⊢

end NR53.Locations
