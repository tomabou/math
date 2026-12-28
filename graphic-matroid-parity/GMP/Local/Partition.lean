import GMP.Local.Plain

/-!
# Decomposing a normalized contribution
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

theorem portions (v : h.InsideSignal i Q C) (x : Node n m) :
    C x = (if h.exposedHere i x then C x else 0) +
      ∑ j ∈ h.children i, h.limitTo j C x := by
  by_cases found : ∃ j ∈ h.children i, x ∈ h.members j
  · obtain ⟨j,mj,mx⟩ := found
    have off : ¬h.exposedHere i x := fun yes => yes.2 _ mj mx
    rw [ite_eq_right off,zero_add,sum_eq_single_of_mem j mj,limitTo,ite_eq_left mx]
    intro u mu diff
    exact ite_eq_right (fun yes => disjoint_left.mp (h.child_disjoint mu mj diff) yes mx)
  push Not at found
  rw [sum_eq_zero (fun j mj => show h.limitTo j C x = 0 from ite_eq_right (found j mj)),add_zero]
  split
  · rfl
  next no => exact of_not_not (fun nz => no ⟨(mem_inter.mp (v _ nz)).1,found⟩)

theorem portions_at (v : h.InsideSignal i Q C) (low : h.LowAt i f C) (x : Node n m) :
    C x = h.plain i (fun u => u + f < h.day i) C x +
      h.plain i (fun u => u + f = h.day i) C x + ∑ j ∈ h.children i, h.limitTo j C x := by
  refine (h.portions v x).trans (congrArg (· + _) ?_)
  by_cases off : C x = 0
  · simp [plain,off]
  have le := low _ off
  unfold plain
  split_ifs <;> simp_all only [true_and,add_zero,zero_add] <;> grind

theorem amount_split (run : Change.Lineage G.matrix s t h.code)
    (lit : h.Lit Q) (mz : z ∈ h.members i) (ok : h.Adjusted i Q (h.level z) y C) :
    h.amount z C =
      h.amount z (h.plain i (fun u => u + h.level z = h.day i) C) +
      ∑ j ∈ h.children i, h.amount z (h.limitTo j C) := by
  have low := ok.low lit
  have off := h.plain_lower run (lit _ ok.keep).witness mz ok.high ok.legal low
  apply Eq.trans _ (show h.amount z (h.plain i (fun u => u + h.level z < h.day i) C) + _ = _
    from by rw [off,zero_add])
  simp only [amount_eq]
  rw [sum_comm (s := h.children i),← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul,← add_mul,← add_mul,h.portions_at ok.legal.inside low x,add_assoc]

end GMP.Panels.FrozenChart
