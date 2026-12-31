import Rank2.Forest.PrimalDegree

/-! The existence of a finite working field follows from the output
semantics, without reference to a particular alphabet construction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Pencil Module

variable {n p m k : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n p m K} {y : Report n p m} {x : Fin m → K} {full : Bool}

theorem Realization.descend {f : K →+* L}
    (h : Realization full (extend f a) y (f ∘ x)) : Realization full a y x := by
  obtain ⟨hr,hn,hs,I,J,hI,hJ,hd⟩ := h
  refine ⟨recorded_extend.mp hr,?_,?_,I,J,hI,hJ,?_⟩
  · rw [numeric,at_extend,rank_map] at hn; exact hn
  · intro i
    simpa using hs i
  · rw [at_extend,Matrix.submatrix_map] at hd
    change (f.mapMatrix ((atPoint a (Support.all m) x).submatrix I J)).det ≠ 0 at hd
    rw [← RingHom.map_det] at hd
    exact fun e => hd (e ▸ map_zero f)

theorem finite_realization {Y : Solution n p m k K} (h : (law full).Valid a Y) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (x : Fin m → L), finrank K L ≤ k ∧
      Realization full (extend (algebraMap K L) a) Y.1 x := by
  let L := AlgebraicClosure K
  obtain ⟨⟨t,ht⟩,hr⟩ := h.2.1 L (algebraMap K L)
  obtain ⟨E,hE,hk,he⟩ := ht.finite
  let v : Fin m → E := fun i => ⟨t i,he i⟩
  let f : E →+* L := E.val.toRingHom
  refine ⟨E,inferInstance,inferInstance,hE,v,hk,?_⟩
  apply Realization.descend (f := f)
  exact hr t ht

theorem Valid.finite {Y : Solution n p m k K} (h : Valid a Y) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (x : Fin m → L), finrank K L ≤ k ∧
      Realizes (extend (algebraMap K L) a) Y.1 x :=
  finite_realization (full := true) h

end Rank2.Primal

