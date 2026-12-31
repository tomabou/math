import Rank2.Large.Replace

/-! Exact number of queued columns in a local expansion. The normalized
panel of new constraints only needs to supply a basis modulo the old
space. This bound telescopes over partitions that may merge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Finset Module
variable {m : ℕ} {K I : Type} [Field K] [Fintype I] {p : Zones (Fin m)}
  {G : Finset (Fin m)} {V : Submodule K (Line m → K)}
  {P : Matrix (Line m) (Line m) K} {J : Finset (Line m)}
  {Q : Matrix (Line G.card) (Line G.card) K}
  {D : Finset I} {X : Matrix (Line G.card) I K}

def pushSpace (G : Finset (Fin m)) (X : Matrix (Line G.card) I K) :=
  X.mulVecLin.range.map (axis K G)ᵀ.mulVecLin

theorem Chart.stretch (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G)
    (hq : Scheme.Expanded Q D (Large.portion G V) X) :
    Scheme.Expanded (Large.patch G P Q) D V ((axis K G)ᵀ * X) := by
  have hf := hq.full
  have h := congrArg (fun Y : Submodule K (Line G.card → K) =>
    V ⊔ Y.map (axis K G)ᵀ.mulVecLin) hf
  rw [Submodule.map_sup,← sup_assoc,sup_eq_left.mpr (portion_lift hv hg),
    Submodule.map_sup,← sup_assoc,sup_eq_left.mpr (portion_lift hv hg),
    ← space_map,← LinearMap.range_comp,← Matrix.mulVecLin_mul] at h
  obtain ⟨F,hF⟩ := hq.chart
  have hc := hp.patch hv hg hF
  rw [← LinearMap.range_comp,← Matrix.mulVecLin_mul] at hc
  refine ⟨h,⟨_,hc⟩,?_⟩
  rw [hp.dim,hc.dim,patchSet_size]
  have hh := hq.count
  rw [(hp.portion hv hg).dim,hF.dim] at hh
  have he := patchSet_size G J (inside G J)
  rw [patchSet_self] at he
  omega

theorem Chart.recalibrate (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G)
    {F : Finset (Line G.card)} (hq : Chart Q F (Large.portion G V)) :
    Chart (Large.patch G P Q) (patchSet G J F) V := by
  have hf : Chart Q F (Large.portion G V ⊔ ⊥) := by rwa [sup_bot_eq]
  simpa only [Submodule.map_bot,sup_bot_eq] using hp.patch hv hg hf

omit [Fintype I] in
theorem Generated.both {E : Type} {g : Gauge K} {b : ℕ}
    {V U : Submodule K (E → K)} (hv : Generated g b V) (hu : Generated g b U) :
    Generated g b (V ⊔ U) := by
  obtain ⟨S,rfl,hs⟩ := hv
  obtain ⟨T,rfl,ht⟩ := hu
  exact ⟨S ∪ T,span_union _ _,fun x hx => Or.elim hx (hs x) (ht x)⟩

theorem Generated.axis {g : Gauge K} {b : ℕ} (hb : 2 ≤ b) (hx : Small g b X) :
    Generated g b ((Large.axis K G)ᵀ * X).mulVecLin.range := by
  refine ⟨Set.range ((Large.axis K G)ᵀ * X).col,(Matrix.range_mulVecLin _).symm,?_⟩
  rintro v ⟨j,rfl⟩ i
  rw [Matrix.col_mul_eq_mulVec_col]
  by_cases h : i.1 ∈ G
  · obtain ⟨u,rfl⟩ := label_onto h
    rw [lifted_at]
    exact hx u j
  · rw [lifted_off _ _ h]
    exact (height_zero g).trans hb

end Rank2.Large
