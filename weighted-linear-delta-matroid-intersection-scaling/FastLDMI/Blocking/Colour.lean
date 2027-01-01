import FastLDMI.Blocking.Live
import Mathlib.Data.Finset.Card

/-! Colour merging and the decreasing potential for failed comparisons. -/

namespace FastLDMI.Blocking.Root
variable {X : Type} [DecidableEq X] {R : Reach X}
  {c : X → X} {e f : X} {L : List X}

def merge (c : X → X) (e f u : X) := if c u = c f then c e else c u

theorem merge_sound (s : R.Sound c) (he : R.live e) (hf : R.live f) (bad : ¬ R.apart e f) :
    R.Sound (merge c e f) := by
  have same {u v} (eq : c u = c v) : ¬ R.apart u v := fun a => s a eq
  have both {u v} (hu : c u = c e) (hv : c v = c f) : ¬ R.apart u v :=
    R.trans (same hu) he (R.trans bad hf (same hv.symm))
  intro u v a eq
  unfold merge at eq
  split_ifs at eq with hu hv hv
  · exact s a (hu.trans hv.symm)
  · exact both eq.symm hu (R.flip a)
  · exact both eq hv a
  · exact s a eq

def colours (L : List X) (c : X → X) := (L.toFinset.image c).card

theorem colours_le (L : List X) (c : X → X) : colours L c ≤ L.length :=
  Finset.card_image_le.trans (List.toFinset_card_le L)

theorem colours_merge (he : e ∈ L) (hf : f ∈ L) (diff : c e ≠ c f) :
    colours L (merge c e f) < colours L c := by
  apply Finset.card_lt_card
  constructor
  · apply Finset.image_subset_iff.mpr
    intro x hx
    unfold merge
    split
    · exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he)
    · exact Finset.mem_image_of_mem _ hx
  · intro bad
    obtain ⟨x,_,a⟩ := Finset.mem_image.mp (bad
      (Finset.mem_image_of_mem c (List.mem_toFinset.mpr hf)))
    unfold merge at a
    split at a
    · exact diff a
    · contradiction

end FastLDMI.Blocking.Root
