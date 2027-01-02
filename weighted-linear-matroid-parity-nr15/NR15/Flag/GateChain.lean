import NR15.Flag.GatePhysical

/-! Concatenate unequal, independently numbered layers starting at
the observed retiring label at the top. Witnesses live only in the
proof, and can be chosen after every update has been computed. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open Finset NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags

variable {L n : ℕ} {cost : ℕ → ℕ} {hit : ℕ → Prop}
  {X : ℕ → Type} {prior : ∀ j, X j → Prop}

theorem descending
    (advance : ∀ i < n, ∀ x : X (i+1),
       ∃ y : X i, Limited L (cost i) (hit i) (prior i y) (prior (i+1) x))
    (start : X n) :
    ∃ older : ℕ → Prop, older n = prior n start ∧
      ∀ i < n, Limited L (cost i) (hit i) (older i) (older (i+1)) := by
  induction n with
  | zero => exact ⟨fun _ => prior _ start,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨y,h⟩ := advance n (Nat.lt_succ_self n) start
    obtain ⟨p,e,k⟩ := ih (fun i l => advance _ (Nat.lt_succ_of_lt l)) y
    refine ⟨fun i => if i = n+1 then prior (n+1) start else p i,by simp,?_⟩
    intro i u
    by_cases q : i = n
    · subst i
      simpa [e] using h
    simp only [ite_eq_right (show i ≠ n + 1 from u.ne),
      ite_eq_right (show i + 1 ≠ n + 1 from by omega)]
    exact k _ (by omega)

structure Leg {F N H D : Type} [Field F] [DecidableEq N]
    (Q : H → Tagged F N D) (stem : H → N) (j : H) (B : Finset D) where
  value : Channel F N
  valid : Value Q j B value
  alive : response (coord F (stem j)) value ≠ 0

namespace Leg
variable {F N H D : Type} [Field F] [DecidableEq N]
    {Q : H → Tagged F N D} {stem : H → N} {j : H} {B : Finset D}

def earlier (P : Submodule F (N → F)) (x : Leg Q stem j B) :=
  response (coord F (stem j)) x.value ∈ P

end Leg

theorem overlap [DecidablePred hit]
    (advance : ∀ i < n, ∀ x : X (i+1),
       ∃ y : X i, Limited L (cost i) (hit i) (prior i y) (prior (i+1) x))
    (start : X n) :
    L * #((range n).filter hit) ≤ L + ∑ i ∈ range n, cost i := by
  obtain ⟨_,_,w⟩ := descending advance start
  exact (Limited.passage w).count

end NR15.Flag.Pf.Tag.Setting
