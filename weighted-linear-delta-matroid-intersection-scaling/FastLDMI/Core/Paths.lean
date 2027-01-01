import LDMI.Matching

/-!
# A component starting at a terminal

The union of a perfect matching and a matching missing the terminals
has a path through each terminal. Only its vertex set is needed here.
-/
open Finset LDMI
namespace FastLDMI

variable {V : Type} [DecidableEq V] {p m : V → V} {s t : Finset V}

set_option maxHeartbeats 500000 in
theorem path_vertices (ht : t ⊆ s) (hp : Paired p (s \ t))
    (hm : Paired m s) {x : V} (hx : x ∈ t) :
    ∃ c ⊆ s, x ∈ c ∧ Paired p (c \ t) ∧ Paired m c ∧ (c ∩ t).card = 2 := by
  induction s using Finset.strongInductionOn generalizing t x with
  | _ s ih =>
    let y := m x
    have hs := ht hx
    have hy : y ∈ s := hm.mem hs
    have ne : y ≠ x := hm.ne hs
    have hxy : ({x,y} : Finset V) ⊆ s := by grind
    have mxy : Paired m {x,y} := hm.pair hs
    by_cases hyt : y ∈ t
    · refine ⟨{x,y}, hxy, by simp, ?_, mxy, ?_⟩
      · rw [show ({x,y} : Finset V) \ t = ∅ by ext; grind]
        exact Paired.empty p
      · rw [inter_eq_left.mpr (show ({x,y} : Finset V) ⊆ t by grind)]
        simp [ne.symm]
    let z := p y
    have hy' : y ∈ s \ t := mem_sdiff.mpr ⟨hy,hyt⟩
    have hz' : z ∈ s \ t := hp.mem hy'
    have hz := (mem_sdiff.mp hz').1
    have hzt := (mem_sdiff.mp hz').2
    have hzy : z ≠ y := hp.ne hy'
    have hzx : z ≠ x := fun e => hzt (e.symm ▸ hx)
    let u := insert z (t.erase x)
    have sub : u ⊆ s \ {x,y} := by unfold u; grind
    have ep : (s \ {x,y}) \ u = (s \ t) \ {y,z} := by
        ext i
        unfold u
        simp only [mem_insert,mem_singleton,mem_sdiff,mem_erase]
        grind (ematch := 0)
    have pp : Paired p ((s \ {x,y}) \ u) := by rw [ep]; exact hp.remove hy'
    obtain ⟨c,hc,hz,cp,cm,k⟩ :=
      ih _ (sdiff_ssubset hxy (by simp)) sub pp (hm.remove hs) (mem_insert_self z _)
    have nexc : x ∉ c := by grind
    have neyc : y ∉ c := by grind
    refine ⟨{x,y} ∪ c, union_subset hxy (hc.trans sdiff_subset), by simp, ?_,
      mxy.union cm, ?_⟩
    · have e : ({x,y} ∪ c) \ t = {y,z} ∪ (c \ u) := by
        ext i
        unfold u
        simp only [mem_insert,mem_singleton,mem_union,mem_sdiff,mem_erase]
        grind (ematch := 0)
      rw [e]; exact (hp.pair hy').union cp
    · have e : ({x,y} ∪ c) ∩ t = insert x ((c ∩ u).erase z) := by
        ext i
        unfold u
        simp only [mem_insert,mem_singleton,mem_inter,mem_union,mem_erase]
        grind (ematch := 0)
      have h : z ∈ c ∩ u := mem_inter.mpr ⟨hz,mem_insert_self ..⟩
      rw [e, card_insert_of_notMem (by simp [nexc]), card_erase_of_mem h, k]

end FastLDMI
