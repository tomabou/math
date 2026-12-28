import GMP.Panels.PfRows

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset Matrix
open UMP.HI.Face.Stair.Direct

variable {V I J : Type} {t : State V Bit} {base : V → Bool} {x y : V}

def contact (t : State V Bit) := Matrix.of (bit t.A)

theorem bit_symmetric (t : State V Bit) (x y : V) : bit t.A x y = bit t.A y x := by
  by_cases h : Adj t.A x y
  · rw [bit_one h,bit_one h.symm]
  · rw [GMP.Search.Physical.zero h,GMP.Search.Physical.zero (fun p : Adj t.A y x => h p.symm)]

theorem transpose (t : State V Bit) : (contact t).transpose = contact t :=
  Matrix.ext fun i j => bit_symmetric t j i

theorem oriented (bi : Bipartite base t.A) (hx : base x = true) :
    bit t.A x y = t.A x y := by
  by_cases nz : t.A x y ≠ 0
  · rw [bit_one (t := t) (.inl nz),nonzero _ nz]
  have no : ¬Adj t.A x y :=
    fun q => Bool.noConfusion (hx.symm.trans (bi y x (q.resolve_left nz)).2)
  exact (GMP.Search.Physical.zero no).trans (not_not.mp nz).symm

theorem split_matrix (bi : Bipartite base t.A)
    {r : I → V} {c : J → V} (hr : ∀ i, base (r i) = true) (hc : ∀ j, base (c j) = false) :
    (contact t).submatrix (Sum.elim r c) (Sum.elim r c) =
      skew (Matrix.of (fun i j => t.A (r i) (c j))) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact GMP.Search.Physical.zero (fun edge : Adj t.A (r i) (r j) =>
        bi.flip edge ((hr i).trans (hr j).symm))
    | inr j => exact oriented bi (hr i)
  | inr i =>
    cases j with
    | inl j =>
      change bit t.A (c i) (r j) = -t.A (r j) (c i)
      rw [bit_symmetric,oriented bi (hr j)]
      exact (show ∀ z : Bit, z = -z by decide) _
    | inr j => exact GMP.Search.Physical.zero (fun edge : Adj t.A (c i) (c j) =>
        bi.flip edge ((hc i).trans (hc j).symm))

variable [Fintype I] [Fintype J] [DecidableEq V]
  {r : I → V} {c : J → V} (bi : Bipartite base t.A)
  (hr : ∀ i, base (r i) = true) (hc : ∀ j, base (c j) = false)
  (ir : Function.Injective r) (ic : Function.Injective c)

include hr hc ir ic bi

theorem cardinality [Fintype V] (nz : value t (univ.image r ∪ univ.image c) ≠ 0) :
    Fintype.card I = Fintype.card J := by
  let price (x) : ℤ := if base x then 1 else -1
  rw [Pf.sum] at nz
  obtain ⟨M,m,_⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨a,d⟩ := mem_terms.mp m
  have bal : endpointSum M price = 0 := by
    apply sum_eq_zero
    intro e me
    obtain ⟨l,r⟩ := bi _ _ (d e me).1
    simp [price,l,r]
  rw [← sum_degree] at bal
  unfold Matches at a
  simp_rw [a] at bal
  have sep : Disjoint (univ.image r) (univ.image c) := by
    apply disjoint_left.mpr
    rintro _ l h
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact Bool.noConfusion ((hc j).symm.trans (eq ▸ hr i))
  rw [sum_hit,sum_union sep,sum_image ir.injOn,sum_image ic.injOn] at bal
  simp [price,hr,hc] at bal
  omega

end GMP.Panels.Pf
