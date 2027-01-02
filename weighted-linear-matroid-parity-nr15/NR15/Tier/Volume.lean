import NR53.TwoPart
import Mathlib.LinearAlgebra.Determinant

/-!
A sign-coherent top-degree functional. On products of exactly one
vector per dimension it detects linear independence, in every
characteristic.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset ExteriorAlgebra
variable {F R I V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem word_list (v : I → V) (l : List I) :
    word F v l = (l.map (gen F ∘ v)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [word,ih]

theorem word_alt (v : I → V) (l : List I) :
    word F v l = ιMulti F l.length (v ∘ l.get) := by
  rw [word_list,ιMulti_apply]
  have h := List.ofFn_comp' l.get (gen F ∘ v)
  rw [List.ofFn_get] at h
  exact h.symm ▸ rfl

theorem enumeration (l : List I) (h : l.Nodup) (all : ∀ i, i ∈ l) :
    Function.Bijective l.get :=
  ⟨List.nodup_iff_injective_get.mp h,fun i => List.mem_iff_get.mp (all i)⟩

variable [Fintype I] [Fintype R] [DecidableEq R]

def top (F R : Type) [Field F] [Fintype R] : Dual F (Ext F (R → F)) :=
  vac.toLinearMap.comp (strip (univ.toList.map (coord F)))

theorem top_live {n : ℕ} (eq : n = Fintype.card R) :
    ∃ x : Fin n → R → F, top F R (ιMulti F n x) = 1 := by
  let u := (univ : Finset R).toList
  have r : n = u.length := by simp [u,eq]
  clear eq
  subst n
  exact ⟨axis F ∘ u.get,by
    rw [← word_alt,top,LinearMap.comp_apply]
    change vac (strip (u.map (coord F)) (word F (axis F) u)) = 1
    rw [normalized (nodup_toList _), map_one]⟩

omit [DecidableEq R] in
theorem word_size (v : I → R → F) {l : List I}
    (h : l.Nodup) (all : ∀ i, i ∈ l) (live : word F v l ≠ 0) :
    LinearIndependent F v ∧ Fintype.card I ≤ Fintype.card R := by
  let e := Equiv.ofBijective _ (enumeration l h all)
  have t : LinearIndependent F v := by
    by_contra n
    rw [word_alt] at live
    exact live ((ιMulti F l.length).map_linearDependent (v ∘ e)
      (mt (linearIndependent_equiv e).mp n))
  exact ⟨t,by simpa [finrank_pi] using t.fintype_card_le_finrank⟩

theorem top_detect [Nonempty I] (v : I → R → F) {l : List I}
    (h : l.Nodup) (all : ∀ i, i ∈ l) (size : Fintype.card I = Fintype.card R) :
    top F R (word F v l) ≠ 0 ↔ LinearIndependent F v := by
  constructor
  · exact fun n => (word_size v h all (fun e => n (by rw [e,map_zero]))).1
  intro independent n
  let e := Equiv.ofBijective _ (enumeration l h all)
  have q := (linearIndependent_equiv e).mpr independent
  have d : l.length = Fintype.card R := by
    simpa [size] using Fintype.card_congr e
  let : Nonempty (Fin l.length) := Nonempty.map e.symm inferInstance
  let B := Basis.mk q (q.span_eq_top_of_card_eq_finrank
    (by rw [finrank_pi, Fintype.card_fin, d])).ge
  let t := (top F R).compAlternatingMap (ιMulti F l.length)
  have zero : t B = 0 := by
    rw [word_alt] at n
    have b : (B : Fin l.length → R → F) = v ∘ l.get := by simp [B,e]
    rw [b]
    exact n
  have k := t.eq_smul_basis_det B
  rw [zero, zero_smul] at k
  obtain ⟨x,r⟩ := top_live (F := F) d
  have ne : t x ≠ 0 := r.trans_ne one_ne_zero
  exact ne (by rw [k]; rfl)

end NR15.Tier.Exterior
