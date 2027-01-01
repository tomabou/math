import FastLDMI.CounterAudit.Physical

/-! Reverse simulation and exact recovery of the original named output and elapsed time. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Audit.Sites LDMI Arms.Coordinates

variable [DecidableEq V] [Field K] [DecidableEq K]
  {h : V → V} {B : Matrix V V K} {k m : ℕ} {l : List V} {L : List (Label V K)}

theorem drop (z : Survey h B k l L m) : FreshRows h B k l L m := by
  induction z using Survey.rec (motive_2 := fun xs mate v l T P m _ =>
      ∀ t, T = encode t → ChainRows h B k xs mate v l t P m) with
  | empty => exact .empty
  | @init v l P m t w _ ih =>
    rw [prepare_ok] at w
    subst t
    exact .init (ih _ rfl)
  | @leaf xs mate v l T p b a =>
    by_cases z : l.length ≤ 2
    · rw [short_small K v l z] at a
      cases a
      exact .leaf z
    rw [short_large K v l (by omega)] at a
    cases a
  | @split xs mate v l T c P u L R j b m a x w r _ _ g p =>
    rename_i t e
    have y : 2 < l.length := by
      by_contra! z
      rw [short_small K v l z] at x
      cases x
    rw [short_large K v l y] at x
    cases x
    rw [e,divideAt_ok] at w
    subst c
    exact .split (c:=DNS.cut B mate xs k v l t) y rfl r g (p _ rfl)

theorem survey_iff : Survey h B k l L m ↔ FreshRows h B k l L m := ⟨drop,pad⟩

theorem fresh_iff {P : List (Site V K)} {d : Axis V} {s : Finset V} (a : l = order d s) :
    DNS.Fresh d h B k s P m ↔
      ∃ R, Survey h B k l R m ∧ Audit.Sites.project R = P ∧ Named d R := by
  simp only [survey_iff,Audit.Sites.fresh_iff a]

end Sizes
end
end FastLDMI.CounterAudit
