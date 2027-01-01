import FastLDMI.Audit.Matoya.Views
import FastLDMI.Audit.Matoya.Checked

/-!
# Slot interpretation at the handoffs

The same signed public array is retained by augmentation. The endpoint
array has one integer word per position. At the second handoff the
measured dimension and signed costs already have the argument type of
the scaling driver. These existence lemmas concern the denotations of
the reports. They prescribe no extra array-building step.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Reduction Reduction.Physical
set_option maxRecDepth 3700
variable {n x y W : ℕ}

theorem expanded (J : IntegerInput n x y K) [Field K] [DecidableEq K] :
    asRat (Skew.augment J) = Skew.augment (asRat J) := rfl

private def costAt (J : IntegerInput n x y K) : Vtx n x y → ℤ
  | .inl (.inl (.inl (.inl (.inl e)))) => (J.w e).natAbs
  | .inl (.inl (.inr (.inl (.inl e)))) => (J.w e).natAbs
  | _ => 0

variable [Field K] [DecidableEq K] {J : IntegerInput n x y K} {z : K → Bool}
private theorem costAt_correct (J : IntegerInput n x y K) :
    (fun i => (costAt J i : ℚ)) = (problem J).c := by
  funext i
  change _ = LDMI.Reduction.endpoint (Skew.augment (asRat J)) i
  rcases i with (((((e|_)|_)|((f|_)|_))|_)|_)
  all_goals first
    | exact (Int.cast_natCast _).trans ((asRat_price J _).symm)
    | exact Int.cast_zero

theorem saved {r : Report K (Expanded n x y K × Parity n x y K)}
    (e : (front K n x y).Exec (asRat J) r.erase) :
    ∃ t, frontView t = r := by
  let P := problem J
  let F : Saved n x y K := (Skew.augment J,⟨P.f,P.M,costAt J⟩)
  have a := (Code.limits e).1
  change r.value = (Skew.augment (asRat J),P) at a
  refine ⟨⟨F,r.steps,r.peak⟩,?_⟩
  have b : parityView F.2 = P := by
    change Problem.mk P.f P.M (fun i => (costAt J i : ℚ)) = P
    rw [costAt_correct J]
  change Report.mk (asRat (Skew.augment J),parityView F.2) r.steps r.peak = r
  rw [expanded,b,← a]

theorem prepared {p : Parity n x y K} (h : Valid p W)
    {r : Report K (Whole.FrontOutput n x y K)}
    (e : (shape K n x y).prepare.code.Exec (1,p) r.erase) :
    ∃ t, preparedView t = r := by
  have a := (Whole.prep_slots h e).1
  change r.value.2 = Reduction.Signed.rational (Whole.payload r.value.2) at a
  refine ⟨⟨(r.value.1,Whole.payload r.value.2),r.steps,r.peak⟩,?_⟩
  simp only [preparedView,← a]

theorem ready (test : ZeroOracle z) (skew : IsSkew J) {r : Report K (Saved n x y K)}
    (e : Run ⟨n,x,y⟩ z (front K n x y) (asRat J) (frontView r)) :
    (asRat r.value.1).Good ∧ parityView r.value.2 = supply (asRat r.value.1) ∧
      Valid (parityView r.value.2) (maxWeight J) := by
  have a := (Code.limits (e.erase test)).1
  change (asRat r.value.1,parityView r.value.2) =
    (Skew.augment (asRat J),problem J) at a
  rw [(Prod.mk.inj a).1,(Prod.mk.inj a).2]
  exact ⟨Skew.good (I := asRat J) skew,rfl,valid skew⟩

end FastLDMI.Audit.Matoya
