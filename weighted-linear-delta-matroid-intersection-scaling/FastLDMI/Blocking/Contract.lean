import FastLDMI.Blocking.Port

/-!
One odd block becomes a single vertex. Its row is the linear combination
of original rows with coefficients given by the signed cofactors. This
identity is exact up to two explicit nonzero order signs.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]
  {A : Mat V K} {S T : Finset V} {r : V}

def setRow (A : Mat V K) (r : V) (v : V → K) : Mat V K :=
  fun i j => if i = r then (if j = r then 0 else v j)
    else if j = r then -v i else A i j

theorem setRow_alt (a : Alt A) (r : V) (v : V → K) : Alt (setRow A r v) where
  diag i := by by_cases h : i = r <;> simp [setRow,a.diag,h]
  skew i j := by
    by_cases hx : i = r <;> by_cases hy : j = r <;> simp [setRow,hx,hy,a.skew i j]

def combine (A : Mat V K) (S : Finset V) (w : V → K) (j : V) : K :=
  ∑ i ∈ S, w i * A i j

variable [Fintype V]

def contract (A : Mat V K) (S : Finset V) (r : V) : Mat V K :=
  setRow A r (combine A S (cof A S))

theorem contract_alt (a : Alt A) (S : Finset V) (r : V) : Alt (contract A S r) :=
  setRow_alt a _ _

theorem setRow_pf (a : Alt A) (hr : r ∉ T) (v : V → K) :
    pf (setRow A r v) (insert r T) = sign K T r * ∑ j ∈ T, v j * cof A T j := by
  have sign_eq : sign K (insert r T) r = sign K T r := by
    unfold sign
    rw [prod_insert hr]
    simp [orient]
  have signA := setRow_alt a r v
  rw [expand_pair signA (mem_insert_self _ _),erase_insert hr,sign_eq,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have residual : pf (setRow A r v) (T.erase j) = pf A (T.erase j) := by
    apply pf_congr signA a
    intro x hx y hy
    have xne : x ≠ r := by rintro rfl; exact hr (mem_erase.mp hx).2
    have yne : y ≠ r := by rintro rfl; exact hr (mem_erase.mp hy).2
    simp [setRow,xne,yne]
  have ne : j ≠ r := by rintro rfl; exact hr hj
  rw [residual,setRow,if_pos rfl,if_neg ne,cof,del,if_pos hj]
  ac_rfl

theorem contract_pf (a : Alt A) (d : Disjoint S T) (odd : S.card % 2 = 1)
    (hr : r ∉ T) (one : ∀ m, Match (Edge A) (S ∪ T) m → (ports S m).card = 1) :
    shuffle K S T * pf (contract A S r) (insert r T) =
      sign K T r * pf A (S ∪ T) := by
  rw [contract,setRow_pf a hr,pf_once a d odd one]
  simp only [combine,sum_mul]
  rw [sum_comm]
  ac_rfl

theorem contract_reg (a : Alt A) (d : Disjoint S T) (odd : S.card % 2 = 1)
    (hr : r ∉ T) (one : ∀ m, Match (Edge A) (S ∪ T) m → (ports S m).card = 1) :
    Reg A (S ∪ T) ↔ Reg (contract A S r) (insert r T) := by
  rw [regular_iff a,regular_iff (contract_alt a _ _)]
  have e := contract_pf a d odd hr one
  have ne := not_congr (congrArg (· = 0) e).to_iff
  simpa only [mul_eq_zero,shuffle_ne,sign_ne_zero,false_or] using ne.symm

theorem setRow_scale (a : Alt A) (hr : r ∉ T) {u v : V → K} {c : K}
    (nz : c ≠ 0) (prop : ∀ j ∈ T, v j = c * u j) :
    Reg (setRow A r v) (insert r T) ↔ Reg (setRow A r u) (insert r T) := by
  rw [regular_iff (setRow_alt a _ _),regular_iff (setRow_alt a _ _),setRow_pf a hr,
    setRow_pf a hr]
  have e : ∑ j ∈ T, v j * cof A T j = c * ∑ j ∈ T, u j * cof A T j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [prop j hj,mul_assoc]
  simp [e,nz,sign_ne_zero]

end
end FastLDMI.Blocking
