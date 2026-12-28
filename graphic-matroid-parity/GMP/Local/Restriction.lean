import GMP.Local.Vacant

/-!
# Restriction to each immediate child

Only the bound at the parent and the tip equations are needed.
The child may have the same exposed height as the parent.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem limit_legal (hi : h.family.keep k i) (mj : j ∈ h.children i)
    (v : h.Legal i Q f C) (low : h.LowAt i f C) (bud : C (h.bud j) = 0) :
    h.Legal j Q f (h.limitTo j C) := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp mj
  have inside := h.limit_inside v.inside j
  refine ⟨inside,h.kill_inside hj.1 inside ?_,?_⟩
  · intro x mx tip
    have zero (y) (_ : y ∈ h.members i) (out : y ∉ h.members j) (adj : Adj t.A x y) :
        C y = 0 := by
      rw [(h.outside_tip hj (mem_inter.mp mx).1 out adj tip).2,bud]
    obtain ⟨e,me,rfl⟩ := tip
    rw [h.restrict_eq v.inside zero,v.killed e me]
  intro x mx nz
  by_contra! lt
  have zero (y) (my : y ∈ h.members i) (out : y ∉ h.members j) (adj : Adj t.A x y) :
      C y = 0 := by
    by_contra ne
    have le := h.separate_child hi mj (mem_inter.mp mx).1 my out adj
    have u := low y ne
    omega
  rw [h.restrict_eq v.inside zero] at nz
  exact lt.not_ge (v.grade x (h.zones sub.1 mx) nz)

theorem stay_below (w : h.Witness i Q) (mj : j ∈ h.children i)
    (high : h.target i Q < f) : h.base j < f ∨ ¬h.used Q j := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp mj
  by_cases occ : h.used Q j
  · exact .inl (lt_trans occ ((w.target_mono hj sub.1 occ).trans_lt high))
  exact .inr occ

theorem lower_legal (w : h.Witness i Q) (mj : j ∈ h.children i)
    (high : h.target i Q < f) (v : h.Legal i Q f C) (low : h.LowAt i f C) :
    h.Legal j Q f (h.limitTo j C) :=
  h.limit_legal w.keep mj v low (h.no_bud w.keep mj v low (h.stay_below w mj high))

theorem limit_empty (w : h.Witness i Q) (mj : j ∈ h.children i)
    (empty : ¬h.used Q j) (high : h.target i Q < f)
    (v : h.Legal i Q f C) (low : h.LowAt i f C) :
    h.majorPart (h.limitTo j C) = 0 := by
  have hj := (h.mem_children.mp mj).1
  have child := h.lower_legal w mj high v low
  funext x
  by_contra nz
  have here := h.major_inside hj.1 child.inside nz
  obtain ⟨p,mp,_⟩ := h.original_iff.mp here
  exact empty (h.used_iff.mpr ⟨p,mp⟩)

end GMP.Panels.FrozenChart
