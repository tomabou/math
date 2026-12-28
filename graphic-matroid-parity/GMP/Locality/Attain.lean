import GMP.Locality.Positions
import GMP.Locality.Extreme
import GMP.Locality.Sharp

/-!
# Exact minimum numbers of endpoint observations

For every q ≤ m, the same dimensions and the same q-label optimum
can occur with a minimum certificate of size 2m + 2q or of size 4m.
In the second family every certificate fixes every position.
-/

namespace GMP.Execution.Locality

open Finset Joining

variable {n m q : ℕ}

/-- Size of a least certificate ensuring that the fixed set J is
a maximum under every completion of the unobserved endpoints. -/
def CertificateSize (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) (k : ℕ) : Prop :=
  (∃ I, Certifies I G.edge J ∧ I.card = k) ∧ ∀ I, Certifies I G.edge J → k ≤ I.card

theorem CertificateSize.optimum {G : Instance (Fin n) (Fin m)}
    {J : Finset (Fin m)} {k : ℕ} (h : CertificateSize G J k) : G.Maximum J := by
  obtain ⟨_,ok,_⟩ := h.1
  exact ok.original

namespace Sharp

theorem minimum (J : Finset (Fin m)) :
    CertificateSize (exampleGraph J) J (2*m + 2*J.card) := by
  constructor
  · refine ⟨paired (fixed J),?_,(count_paired _).trans (count J)⟩
    intro f hold
    apply optimum (H := ⟨f⟩)
    intro i hi
    exact Prod.ext ((hold i).1 (mem_paired.mpr hi)).symm
      ((hold i).2 (mem_paired.mpr hi)).symm
  intro I h
  have ample : 2*J.card+3 ≤ Fintype.card (Fin (3*m+3)) := by
    rw [Fintype.card_fin]
    exact room J
  simpa only [Fintype.card_fin] using h.lower ample

end Sharp

namespace Extreme

theorem all_slots (small : q ≤ m) (room : 2*q+3 ≤ n)
    {I : Finset (Endpoint (Fin m))}
    (h : Certifies I (graph m room).edge (first m q)) : I = univ := by
  have enough : 2*(first m q).card+3 ≤ Fintype.card (Fin n) := by
    rw [size small,Fintype.card_fin]
    exact room
  let F := Joining.fixed I univ
  have full : F = univ := by
    apply all_edges room
    · intro i hi
      exact mem_fixed.mpr ⟨mem_univ _,(mem_fixed.mp (h.selected hi)).2⟩
    · intro B count
      have agree : Instance.positions B ∩ F = Joining.fixed I (paired B) := by
        ext i
        simp [F,Instance.positions]
      rw [agree]
      exact h.blocks enough B count
  apply eq_univ_of_forall
  rintro ⟨e,b⟩
  have both := (mem_fixed.mp (show e ∈ F by rw [full]; exact mem_univ _)).2
  cases b
  · exact both.1
  exact both.2

theorem minimum (small : q ≤ m) (room : 2*q+3 ≤ n) :
    CertificateSize (graph m room) (first m q) (4*m) := by
  have count : (univ : Finset (Endpoint (Fin m))).card = 4*m := by
    simp [Endpoint]
    omega
  constructor
  · refine ⟨univ,?_,count⟩
    intro f hold
    have same : (graph m room).edge = f := by
      funext i
      exact Prod.ext ((hold i).1 (mem_univ _)) ((hold i).2 (mem_univ _))
    rw [← same]
    exact optimum m room
  intro I h
  rw [all_slots small room h,count]

end Extreme

/-- The two certificate sizes occur for identical values of n, m,
and q, even with the very same optimal label set. This includes
q = 0, q = m, and the empty input. -/
theorem attain (small : q ≤ m) :
    ∃ G H : Instance (Fin (3*m+3)) (Fin m), ∃ J : Finset (Fin m), J.card = q ∧
      G.Maximum J ∧ H.Maximum J ∧
      CertificateSize G J (2*m + 2*q) ∧ CertificateSize H J (4*m) := by
  let J := Extreme.first m q
  have size : J.card = q := Extreme.size small
  have lo := Sharp.minimum J
  rw [size] at lo
  have hi := Extreme.minimum small (show 2*q+3 ≤ 3*m+3 by omega)
  exact ⟨_,_,J,size,lo.optimum,hi.optimum,lo,hi⟩

end GMP.Execution.Locality
