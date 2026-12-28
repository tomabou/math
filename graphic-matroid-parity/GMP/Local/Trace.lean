import GMP.Local.ReadName
import GMP.Local.Restriction

/-!
# Every equal-height descent preserves the reader test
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

def Locator (i : ℕ) (Q : UMP.Selection m) (y : Node n m) :=
  ∃ j, h.Seat i Q j ∧ h.ReaderBand j Q y

theorem located (loc : h.Locator i Q y) : y ∈ h.members i :=
  loc.elim fun _ p => p.1.sub p.2.1

theorem next_locator (lit : h.Illuminated Q) (hi : h.family.keep k i)
    (mj : j ∈ h.children i) (eq : h.reaches i Q j) (loc : h.Locator i Q y) :
    h.Locator j Q y := by
  obtain ⟨u,seat,band⟩ := loc
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp mj
  obtain ⟨x,on⟩ := lit.exits _ hi (h.used_ancestor sub.1 eq.1)
  have contains := seat.contains hi on hj sub.1 ((h.enter_equal hi mj on).mpr eq)
  exact ⟨u,⟨seat.keep,contains,seat.busy,seat.same.trans eq.2.symm,seat.last⟩,band⟩

theorem read_low (lit : h.Lit Q) (hi : h.family.keep k i) (loc : h.Locator i Q y)
    (high : h.target i Q < f) (tight : h.day i < h.target i Q + f)
    (v : h.Legal i Q f C) (low : h.LowAt i f C) : C y = 0 := by
  induction i using Nat.strong_induction_on generalizing C with
  | h i ih =>
    obtain ⟨u,seat,band⟩ := loc
    by_cases same : h.members i ⊆ h.members u
    · obtain rfl : i = u := h.frame.date.distinct hi.1 seat.keep.1 (Subset.antisymm same seat.sub)
      by_contra on
      have := low y on
      rcases band.2 with b|b <;> omega
    obtain ⟨j,mj,sub⟩ := h.child_of hi seat.keep ⟨seat.sub,same⟩
    obtain ⟨hj,up,_⟩ := h.mem_children.mp mj
    have parent := (lit _ hi).witness
    have used := h.used_ancestor sub seat.busy
    have level := parent.target_mono hj up.1 used
    have lower := (lit _ hj).witness.target_mono seat.keep sub seat.busy
    have same : h.target j Q = h.target i Q := by have := seat.same; omega
    have locate : h.Locator j Q y :=
      ⟨u,⟨seat.keep,sub,seat.busy,seat.same.trans same.symm,seat.last⟩,band⟩
    have legal := h.lower_legal parent mj high v low
    have under := h.under_limit (h.under_of_low low tight) j
    have small := h.under_low (lit _ hj) legal (same.symm ▸ under)
    have before := h.earlier hi mj
    have result := ih _ (h.before hi mj) hj locate (by omega) (by omega) legal small
    rwa [limitTo,ite_eq_left (sub band.1)] at result

end GMP.Panels.FrozenChart
