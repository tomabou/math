import FastLDMI.Blocking.Pipe.Series.ReadyRows

/-! Inserting new positions cannot revive an older unreachable row. Old live rows stay reachable. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Active
variable {L H J : Finset (Fin N)} {A B E : Table N K} {a b : Fin N → K}

structure Insertions (A B : Table N K) (S L R H U : Finset (Fin N)) : Prop where
  kept : L ⊆ H
  fresh : H \ L ⊆ U
  entries : ∀ j ∈ L \ S, ∀ i ∈ R ∪ U, B j i = if i ∈ R then A j i else 0

namespace Insertions
variable (p : Insertions A B S L R H U) (before : Mosaic.PathSet A L S R)
    (later : Mosaic.PathSet B H S T)
include p before later

theorem preserved : R ⊆ T := by
  by_contra bad
  obtain ⟨i,a,f⟩ := (R \ T).exists_min_image id (sdiff_nonempty.mpr bad)
  obtain ⟨m,d⟩ := mem_sdiff.mp a
  have h := mem_sdiff.mpr ⟨before.2.1 m,show i ∉ S from fun r => d (later.1 r)⟩
  obtain ⟨j,b,g⟩ := (before.2.2.1 i h).mp m
  have w : j ∈ T := by_contra fun z =>
    (before.2.2.2 i h j b g).not_ge (f j (mem_sdiff.mpr ⟨b,z⟩))
  exact d ((later.2.2.1 i (sdiff_subset_sdiff p.kept Subset.rfl h)).mpr
    ⟨j,w,by rw [p.entries _ h _ (mem_union_left _ b),if_pos b];exact g⟩)

theorem among : T ⊆ R ∪ U := by
  by_contra bad
  obtain ⟨i,a,f⟩ := (T \ (R ∪ U)).exists_min_image id (sdiff_nonempty.mpr bad)
  obtain ⟨m,d⟩ := mem_sdiff.mp a
  have h := later.2.1 m
  have y : i ∈ L := by_contra fun n => d (mem_union_right _ (p.fresh (mem_sdiff.mpr ⟨h,n⟩)))
  have z : i ∉ S := fun r => d (mem_union_left _ (before.1 r))
  have k := mem_sdiff.mpr ⟨h,z⟩
  obtain ⟨j,b,g⟩ := (later.2.2.1 i k).mp m
  have w : j ∈ R ∪ U := by_contra fun n =>
    (later.2.2.2 i k j b g).not_ge (f j (mem_sdiff.mpr ⟨b,n⟩))
  have e := mem_sdiff.mpr ⟨y,z⟩
  rw [p.entries _ e _ w] at g
  split at g
  next l => exact d (mem_union_left _ ((before.2.2.1 i e).mpr ⟨j,l,g⟩))
  exact g rfl

theorem prices (g : Guide B S T) : Grows A B S R T :=
  ⟨p.preserved before later,g,fun j m i n =>
    p.entries j (sdiff_subset_sdiff before.2.1 Subset.rfl m) i (p.among before later n)⟩

theorem backward (j : Fin N) (a : j ∈ H \ S) (m : j ∉ U) :
    j ∈ L \ S ∧ Mosaic.Backward A B R T j := by
  have q := mem_sdiff.mp a
  have y : j ∈ L \ S := mem_sdiff.mpr
    ⟨by_contra fun d => m (p.fresh (mem_sdiff.mpr ⟨q.1,d⟩)),q.2⟩
  refine ⟨y,?_⟩
  intro i v h
  rw [p.entries _ y _ (p.among before later v)] at h
  split at h
  next e => exact ⟨i,e,le_rfl,h⟩
  exact (h rfl).elim

end Insertions

end Active

end
end FastLDMI.Blocking.Tree
