import Rank2.Internal.SpecialKeep

/-! Reverse specialization only needs a surviving edge away from
each potential center. The nonstar condition propagates through
the whole chain since edge supports increase. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Plain
open Pencil Transfer Bridge
open Rank2.Prime (H gap clean Edge Silent)
open scoped Matrix
variable {m : ℕ} {K L : Type} [Field K] [Field L]
  {a : Left m K} {b : Right m K} {C : Mid m K}
  {s w : Support m} {i j k : Fin m}
  {F G : Frames m L} {f : K →+* L} {x : Fin m → L} {S : Mid m L}
  {W Z : Cells m K} {D : Cells m L}

def NoStar (W : Cells m K) := ∀ k, ∃ i j, i ≠ k ∧ j ≠ k ∧ Edge W i j

theorem NoStar.mono (hn : NoStar W) (he : Pulse.Includes W D) : NoStar D := by
  intro k
  obtain ⟨i,j,a,b,e⟩ := hn k
  exact ⟨i,j,a,b,he.edge e⟩

theorem noStar (hl : Local a C b (Support.all m))
    (ha : Active a b (Support.all m)) (hc : Cut.Linked (Cut.system hl ha) Set.univ)
    (hn : Cut.NoCenter (Rect.normal a C b)) : NoStar (clean (Rect.normal a C b)) := by
  intro k
  by_contra! h
  apply hn k
  intro i hi
  obtain ⟨j,hj : j = i,l,ll,e⟩ :=
    hc {i} (Set.subset_univ _) ⟨i,rfl⟩ ⟨k,Set.mem_univ _,Ne.symm hi⟩
  subst j
  by_cases he : l = k
  · subst l; exact e
  exact (h i l hi he ((clean_edge _ _ _).mpr e)).elim

theorem reverse (hw : Pulse.Rigid W) (ht : Pulse.Turn W Z k)
    (hz : Silent Z (Support.all m)) (hs : Pulse.Includes Z W) (hn : NoStar Z) :
    Edge Z = Edge W := by
  by_cases hc : Cut.Whole W k
  · obtain ⟨s,u,hm⟩ := ht
    rcases hw.kind with hf|hf
    · ext i j
      refine ⟨fun e => hs.edge e,?_⟩
      intro e
      by_cases h : j = k
      · subst j; exact hm.center hw.standard e
      by_cases l : i = k
      · subst i; exact hz.standard.back (hm.center hw.standard (hw.prime.symm e))
      obtain ⟨p,q,hp,hq,g⟩ := hn k
      have hh := Pulse.scaled hw.silent hf hw.prime (hc i l) (hc j h) e
        (hc p hp) (hc q hq) (hs.edge g) s
      apply hm.edge
      intro hv
      rw [hv,zero_mul] at hh
      have hu : Pulse.value W k s p q ≠ 0 := by
        intro hu; exact g (by rw [Pulse.hit hm,hu,mul_zero])
      exact mul_ne_zero hu e hh.symm
    exact Pulse.half_reverse hw hf ⟨s,u,hm⟩ hz.standard hs
  obtain ⟨s,u,hm⟩ := ht
  rcases hw.kind with hf|hf
  · ext i j
    refine ⟨fun e => hs.edge e,?_⟩
    intro g
    by_cases e : H W i k = 0
    · by_cases l : H W j k = 0
      · exact hm.outer hw.standard e l g
      exact hz.standard.back (Pulse.active_border hm hw.silent hf l e (hw.prime.symm g))
    by_cases l : H W j k = 0
    · exact Pulse.active_border hm hw.silent hf e l g
    exact hm.triangle hw.silent hf hw.prime hc e l g
  exact Pulse.half_reverse hw hf ⟨s,u,hm⟩ hz.standard hs

structure Core (a : Left m K) (C : Mid m K) (b : Right m K) : Prop where
  size : 5 ≤ m
  zero : Vanishes a C b (Support.all m) 0
  active : Active a b (Support.all m)
  atomic : Cut.Atomic (Cut.system zero.local_conditions active) Set.univ
  linked : Cut.Linked (Cut.system zero.local_conditions active) Set.univ
  mark : Cut.Marked (Rect.normal a C b)
  outside : NoStar (clean (Rect.normal a C b))

structure Step (a : Left m K) (C : Mid m K) (b : Right m K)
    (A : Left m L) (B : Mid m L) (d : Right m L) (k : Fin m) : Prop where
  shift : ∃ (f : K →+* L) (x : L) (S : Mid m L),
    Resolves (C.map f) (scales (spike k x)) S ∧
    moveL (C.map f) S (a.map f) = A ∧ advance (C.map f) S = B ∧
      moveR (C.map f) S (b.map f) = d
  preserves : Pulse.Includes (clean (Rect.normal a C b)) (clean (Rect.normal A B d))

variable {A : Left m L} {B : Mid m L} {d : Right m L}

theorem Step.core (hs : Step a C b A B d k) (hp : Expose.Preserve)
    (h : Core a C b) (ha : Active A d (Support.all m)) : Core A B d := by
  obtain ⟨⟨f,x,S,hr,rfl,rfl,rfl⟩,he⟩ := hs
  have hv := h.zero.extend_shift le_rfl f (global _) hr 0
  have hl := h.zero.local_conditions
  have hl' := hv.local_conditions
  refine ⟨h.size,hv,ha,?_,?_,(marked _).mp (he.active ((marked _).mpr h.mark)),h.outside.mono he⟩
  · refine hp f hl h.active h.atomic h.linked hr (h.zero.test f _ (global _) hr) hl' ha ?_
    intro i j e
    unfold Expose.moved
    rw [(hl'.framed ha).hit _ rfl rfl]
    rw [(hl.framed h.active).hit _ rfl rfl] at e
    exact (clean_edge _ _ _).mp (he.edge ((clean_edge _ _ _).mpr e))
  · intro U hu h₁ h₂
    obtain ⟨i,hi,j,hj,g⟩ := h.linked U hu h₁ h₂
    exact ⟨i,hi,j,hj,(clean_edge _ _ _).mp (he.edge ((clean_edge _ _ _).mpr g))⟩

end Rank2.Internal.Plain
