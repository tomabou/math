import GMP.Local.Slices

/-!
# The incoming bud of an empty descendant

If there is a nonzero bud entered by a tip in the descendant,
the tip equation supplies another such bud. The chronological
log forbids this.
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

theorem no_input (hj : h.family.keep k j) (empty : ¬h.used Q j)
    (mx : x ∈ h.members j) (v : h.InsideSignal i Q C) (nz : C x ≠ 0) :
    OnDummy t x := by
  rcases h.surface_iff.mp (mem_inter.mp (v x nz)).2 with ⟨p,mp,b,rfl⟩|m
  · apply (empty _).elim
    rw [h.used_iff]
    refine ⟨p,mem_inter.mpr ⟨mp,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    cases b
    · exact mx
    exact (h.whole hj.1 _).mpr mx
  exact m

theorem no_entry (hj : h.family.keep k j) (empty : ¬h.used Q j)
    (v : h.InsideSignal i Q C) (kill : h.Killed C)
    (me : e ∈ t.dummy) (tip : e.1 ∈ h.members j) : C e.2 = 0 := by
  obtain ⟨ps,log⟩ := h.log
  have bi := (history_core _ h.ok).bi
  by_contra ne
  refine no_dummy_cycle bi log (fun u => C u.2 ≠ 0 ∧ u.1 ∈ h.members j) ?_ me ⟨ne,tip⟩
  rintro u mu ⟨on,here⟩
  have vanish : ∑ x, Physical.bit t.A u.1 x * C x = 0 := kill _ mu
  have next : ∃ x, x ≠ u.2 ∧ Physical.bit t.A u.1 x * C x ≠ 0 := by
    by_contra no
    push Not at no
    rw [sum_eq_single_of_mem u.2 (mem_univ _) (fun x _ diff => no x diff),
      Pf.bit_one (h.walls.own _ mu),one_mul] at vanish
    exact on vanish
  obtain ⟨x,diff,hit⟩ := next
  obtain ⟨edge,nz⟩ := mul_ne_zero_iff.mp hit
  have adj : Adj t.A u.1 x := of_not_not (fun off => edge (Physical.zero off))
  have mem := (h.walls.fence _ (h.frame.date.member hj.1) _ mu here x adj).resolve_right diff
  rcases h.no_input hj empty mem v nz with ⟨w,mw,rfl|rfl⟩
  · exact (h.walls.separate _ mu _ mw adj).elim
  have inside := h.guarded.closed w mw _ (h.frame.date.member hj.1) _ mem (h.walls.own _ mw)
  exact ⟨w,mw,⟨nz,inside⟩,diff,adj⟩

theorem no_bud (hi : h.family.keep k i) (mj : j ∈ h.children i)
    (v : h.Legal i Q f C) (low : h.LowAt i f C) (off : h.base j < f ∨ ¬h.used Q j) :
    C (h.bud j) = 0 := by
  have hj := (h.mem_children.mp mj).1
  rcases off with lt|empty
  · by_contra bad
    have here := (mem_inter.mp (v.inside _ bad)).1
    have eq := h.incoming hi mj here
    have b := low _ bad
    omega
  exact h.no_entry hj empty v.inside v.killed (h.split hj.1).1 (h.split hj.1).2.1

end GMP.Panels.FrozenChart
