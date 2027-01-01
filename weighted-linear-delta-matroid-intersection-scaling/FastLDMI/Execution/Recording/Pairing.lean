import FastLDMI.Execution.Recording.Data

/-! # Lists, alternatives and dependent pairs retain all component values -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

instance [Layout K A] [Layout K B] : Layout K (A ⊕ B) where
  write
    | .inl x => .pair .empty (record K x)
    | .inr y => .pair .on (record K y)
  faithful := by intro x y; cases x <;> cases y <;> simp

instance [Layout K A] : Layout K (Option A) where
  write
    | none => .empty
    | some a => .pair .on (record K a)
  faithful := by intro x y; cases x <;> cases y <;> simp

def spine : List (Datum K) → Datum K
  | [] => .empty
  | x :: l => .pair x (spine l)

theorem spine_injective : Function.Injective (spine (K:=K)) := by
  intro u v e
  induction u generalizing v with
  | nil => cases v <;> simp_all [spine]
  | cons x l ih =>
    cases v with
    | nil => contradiction
    | cons y t =>
      obtain ⟨p,q⟩ := Datum.pair.inj e
      exact congrArg₂ List.cons p (ih q)

instance [Layout K A] : Layout K (List A) where
  write l := spine (l.map (record K))
  faithful := by
    intro l t e
    exact (List.map_injective_iff.mpr (show Function.Injective (record (A:=A) K)
      from fun _ _ => faithful)) (spine_injective e)

instance [Layout K A] : Layout K (ULift.{v} A) :=
  retype K ULift.down (by intro x y e; exact congrArg ULift.up e)

instance {B : A → Type v} [Layout K A] [∀ a, Layout K (B a)] :
    Layout K (Σ a, B a) where
  write x := .pair (record K x.1) (record K x.2)
  faithful := by
    rintro ⟨a,p⟩ ⟨b,q⟩ e
    obtain ⟨h,d⟩ := Datum.pair.inj e
    have ab : a = b := faithful h
    subst b
    exact congrArg (Sigma.mk a) (faithful d)

end
end FastLDMI.Recording
