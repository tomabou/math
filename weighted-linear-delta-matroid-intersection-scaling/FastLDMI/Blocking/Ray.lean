import FastLDMI.Blocking.Grade

/-!
A nonzero scalar factor can be ignored when one of the vectors at a
parent table is changed. The direction is also determined by the family
of nonvanishing linear tests. All statements hold over finite fields.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {U V K : Type} [Field K] {u v w : U → K}

def Ray (v w : U → K) := ∃ c : K, c ≠ 0 ∧ ∀ i, v i = c * w i

@[refl] theorem Ray.refl (v : U → K) : Ray v v := ⟨1,one_ne_zero,fun _ => (one_mul _).symm⟩

@[symm] theorem Ray.symm (h : Ray v w) : Ray w v := by
  obtain ⟨c,nz,e⟩ := h
  exact ⟨c⁻¹,inv_ne_zero nz,fun i => by rw [e,inv_mul_cancel_left₀ nz]⟩

theorem Ray.trans (h : Ray u v) (k : Ray v w) : Ray u w := by
  obtain ⟨c,nz,e⟩ := h
  obtain ⟨d,nz',e'⟩ := k
  exact ⟨c*d,mul_ne_zero nz nz',fun i => by rw [e,e',mul_assoc]⟩

theorem Ray.ne (h : Ray v w) (i : U) : v i ≠ 0 ↔ w i ≠ 0 := by
  obtain ⟨c,nz,e⟩ := h
  rw [e]
  simp [nz]

theorem Ray.supp (h : Ray v w) {S : Finset U} (hw : Supp S w) : Supp S v := by
  obtain ⟨c,nz,e⟩ := h
  exact fun i hi => by rw [e,hw _ hi,mul_zero]

theorem Ray.mix (h : Ray v w) (rows : U → V → K) (S : Finset U) :
    Ray (Blocking.mix rows S v) (Blocking.mix rows S w) := by
  obtain ⟨c,nz,e⟩ := h
  exact ⟨c,nz,fun x => by simp [Blocking.mix,e,mul_assoc,mul_sum]⟩

variable [Fintype U]

def test (z v : U → K) := ∑ i, z i * v i

theorem Ray.test_iff (h : Ray v w) (z : U → K) :
    test z v ≠ 0 ↔ test z w ≠ 0 := by
  obtain ⟨c,nz,e⟩ := h
  have a : test z v = c * test z w := by
    rw [test,test,mul_sum]
    exact sum_congr rfl fun i _ => by rw [e,mul_left_comm]
  simp [a,nz]

theorem test_basis [DecidableEq U] (i : U) (v : U → K) : test (basis i) v = v i := by
  simp [test,basis]

theorem test_combine (z z' : U → K) (c : K) (v : U → K) :
    test (fun i => z i - c * z' i) v = test z v - c * test z' v := by
  simp [test,sub_mul,mul_assoc,mul_sum,sum_sub_distrib]

theorem test_mix (z : U → K) (rows : V → U → K) (S : Finset V) (w : V → K) :
    test z (mix rows S w) = ∑ i ∈ S, w i * test z (rows i) := by
  simp only [test,mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm .. 

theorem ray_of_tests [DecidableEq U] (h : ∀ z, test z v ≠ 0 ↔ test z w ≠ 0) : Ray v w := by
  by_cases hw : ∃ i, w i ≠ 0
  · obtain ⟨i,hi⟩ := hw
    have hv := h (basis i)
    rw [test_basis,test_basis] at hv
    refine ⟨v i / w i,div_ne_zero (hv.mpr hi) hi,fun j => ?_⟩
    have eq := not_congr (h (fun k => basis j k - (w j / w i) * basis i k))
    simp only [test_combine,test_basis,not_not,div_mul_cancel₀ _ hi,sub_self,iff_true] at eq
    rw [sub_eq_zero.mp eq]
    ring
  push Not at hw
  refine ⟨1,one_ne_zero,fun i => ?_⟩
  have hv := h (basis i)
  simpa [test_basis,hw] using hv

variable [DecidableEq U] {A : Mat U K} {S : Finset U}

theorem null_ray (a : Alt A) {x : U} (h : cof A S x ≠ 0)
    (k : Null A S w) (nz : ∃ i, w i ≠ 0) : Ray (cof A S) w := by
  obtain ⟨hx,r⟩ := (cof_ne a).mp h
  let c := w x / cof A S x
  have z := cof_null a S
  have eq : Null A (S.erase x) (fun i => w i - c * cof A S i) := by
    constructor
    · intro i hi
      by_cases e : i = x
      · simp [e,c,div_mul_cancel₀ _ h]
      have out : i ∉ S := fun hi' => hi (mem_erase.mpr ⟨e,hi'⟩)
      simp [k.1 _ out,z.1 _ out]
    · intro i hi
      have hi' := (mem_erase.mp hi).2
      rw [mv_sub,k.2 _ hi',z.2 _ hi',mul_zero,sub_zero]
  have e (i) := sub_eq_zero.mp (r _ eq i)
  refine Ray.symm ⟨c,?_,e⟩
  obtain ⟨i,hi⟩ := nz
  intro hc
  exact hi (by rw [e,hc,zero_mul])

theorem pull_update_ray [Fintype V] {B : Mat V K} (a : Alt B)
    {v w : V → K} (h : Ray v w) (rows : U → V → K) (r : U) (S : Finset U) :
    Reg (pull B (Function.update rows r v)) S ↔ Reg (pull B (Function.update rows r w)) S := by
  rw [pull_update a,pull_update a]
  by_cases hr : r ∈ S
  · obtain ⟨c,nz,e⟩ := h
    have reg := setRow_scale (pull_alt a rows) (notMem_erase r S)
      (u := fun j => contact B w (rows j)) (v := fun j => contact B v (rows j)) nz
      (fun j _ => by rw [funext e]; exact contact_scalar _ _ _ _)
    rw [insert_erase hr] at reg
    exact reg
  apply reg_congr
  intro i hi j hj
  have nei : i ≠ r := fun e => hr (e ▸ hi)
  have nej : j ≠ r := fun e => hr (e ▸ hj)
  simp [setRow,nei,nej]

end
end FastLDMI.Blocking
