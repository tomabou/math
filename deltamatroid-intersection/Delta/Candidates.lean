module

public import Delta.Cover
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Vandermonde

/-! The monic candidates, low-degree label vectors, and existence of
an irreducible candidate. -/
@[expose] public section

namespace Delta
namespace Seed
open Polynomial Finset Function
noncomputable section

variable {k K : Type*} [Field k] [Field K] {l p : ℕ}

def vector (a : Fin l → k) : k[X] := ∑ i, C (a i) * X^i.val

def poly (a : Fin l → k) : k[X] := X^l - vector a

theorem vector_low (a : Fin l → k) (i : Fin l) : (vector a).coeff i.val = a i := by
  rw [vector,finsetSum_coeff,sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show i.val ≠ j.val from fun e => hj (Fin.ext e.symm)]
  · simp

theorem vector_high (a : Fin l → k) {i : ℕ} (h : l ≤ i) : (vector a).coeff i = 0 := by
  rw [vector,finsetSum_coeff]
  exact sum_eq_zero fun j _ => by simp [show i ≠ j.val by omega]

theorem vector_short (a : Fin l → k) (h : 0 < l) : (vector a).natDegree < l := by
  have h₁ : (vector a).natDegree ≤ l-1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun _ ht => vector_high a (by omega)
  omega

theorem poly_deg (a : Fin l → k) (h : 0 < l) : (poly a).natDegree = l := by
  rw [poly,natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];exact vector_short a h),
    natDegree_X_pow]

theorem all_monic {f : k[X]} (h : f.Monic) (hl : f.natDegree = l) :
    ∃ a : Fin l → k, poly a = f := by
  refine ⟨fun i => - f.coeff i.val,?_⟩
  ext i
  rw [poly,coeff_sub,coeff_X_pow]
  by_cases hi : i < l
  · rw [ite_eq_right hi.ne,show (vector (fun j : Fin l => -f.coeff j.val)).coeff i =
        -f.coeff i from vector_low _ ⟨i,hi⟩]
    simp
  rw [vector_high _ (le_of_not_gt hi),sub_zero]
  by_cases he : i = l
  · rw [he,← hl,h.coeff_natDegree,ite_eq_left rfl]
  rw [ite_eq_right he,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]

theorem exists_good (p : ℕ) [Fact p.Prime] (hl : 0 < l) :
    ∃ a : Fin l → ZMod p, Irreducible (poly a) := by
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p l)
  have h : (minpoly (ZMod p) b.gen).natDegree = l :=
    b.natDegree_minpoly.trans (b.finrank.symm.trans (GaloisField.finrank p hl.ne'))
  obtain ⟨a,ha⟩ := all_monic (minpoly.monic b.isIntegral_gen) h
  exact ⟨a,ha.symm ▸ minpoly.irreducible b.isIntegral_gen⟩

theorem roots [Finite k] [IsAlgClosed K] {g : k[X]} (hg : Irreducible g) (ι : k →+* K) :
    ∃ θ : Fin g.natDegree → K, Injective θ ∧ ∀ i, eval₂ ι (θ i) g = 0 := by
  classical
  let s := (g.map ι).roots.toFinset
  have hs : s.card = g.natDegree := by
    have hsep : (g.map ι).Separable := (PerfectField.separable_of_irreducible hg).map
    unfold s
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits (g.map ι)).natDegree_eq_card_roots,natDegree_map]
  let e := (s.equivFin.trans (finCongr hs)).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro i
  rw [eval₂_eq_eval_map,← IsRoot.def,← mem_roots (map_ne_zero hg.ne_zero)]
  exact Multiset.mem_toFinset.mp (e i).property

theorem root_dvd {g f : k[X]} {ι : k →+* K} {x : K}
    (hg : Irreducible g) (hx : eval₂ ι x g = 0) :
    eval₂ ι x f = 0 ↔ g ∣ f := by
  let _ := ι.toAlgebra
  have h : aeval x g = 0 := by rw [aeval_def]; exact hx
  rw [← hg.dvd_iff_aeval_eq_zero h,aeval_def]; rfl

theorem distinguish {g : k[X]} {ι : k →+* K} {x : K} (hg : Irreducible g)
    (hx : eval₂ ι x g = 0) (hd : g.natDegree = l) (hl : 0 < l) :
    Injective (fun a : Fin l → k => eval₂ ι x (vector a)) := by
  intro a b he
  have hz : eval₂ ι x (vector a - vector b) = 0 := by rw [eval₂_sub,sub_eq_zero]; exact he
  have ha := vector_short a hl
  have hb := vector_short b hl
  have eq : vector a - vector b = 0 := by
    by_contra hn
    have hh := natDegree_le_of_dvd ((root_dvd hg hx).mp hz) hn
    have := natDegree_sub_le (vector a) (vector b)
    omega
  ext i
  rw [← vector_low a i,← vector_low b i,sub_eq_zero.mp eq]

end
end Seed
end Delta
