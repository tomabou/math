import Rank2.Forest.ExposureRules

/-! Combining finite transcript branches. Each queried entry
adds one unit to the budget even if a later answer makes the
branch inconsistent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


variable {J : Type}

def answers (A : Finset J) (f : J → Tag m) (v : J → Bool) : Claim m :=
  fun _ _ W => ∀ j ∈ A, v j = true ↔ Tag.trueAt W (f j)

def allAnswers (f : J → Tag m) (v : J → Bool) : Claim m :=
  fun _ _ W => ∀ j, v j = true ↔ Tag.trueAt W (f j)

theorem LeadsTo.both (h : LeadsTo P Q) (R : Claim m) : LeadsTo (add P R) (add Q R) :=
  fun hh => ⟨h hh.1,hh.2⟩

namespace Rules

variable (h : Rules G q)
include h

theorem reduce (le : b ≤ c) (h₁ : LeadsTo P Q) (h₂ : q i b Q) : q i c P :=
  h.weaken h₂ le h₁

theorem pay (le : b ≤ c) (h₂ : q i b P) : q i c P :=
  h.weaken h₂ le (fun e => e)

theorem infer (h₁ : LeadsTo P Q) (h₂ : q i b Q) : q i b P :=
  h.weaken h₂ le_rfl h₁

theorem impossible (x : Fin m)
    (h₁ : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → False) :
    q i b P :=
  h.finish x x x (fun hp => (h₁ hp).elim)

theorem collect (A : Finset J) (f : J → Tag m)
    (hk : ∀ v : J → Bool, q i b (add P (answers A f v))) :
    q i (A.card+b) P := by
  induction A using Finset.induction_on generalizing P with
  | empty =>
    rw [Finset.card_empty,zero_add]
    exact h.infer (fun hp => ⟨hp,fun _ he => (Finset.notMem_empty _ he).elim⟩)
      (hk (fun _ => false))
  | @insert j A hj ih =>
    rw [Finset.card_insert_of_notMem hj,add_right_comm,add_comm _ 1]
    apply h.ask (f j)
    intro v
    apply ih
    intro y
    refine h.infer ?_ (hk (Function.update y j v))
    intro K _ W hh
    refine ⟨hh.1.1,?_⟩
    intro k he
    rcases Finset.mem_insert.mp he with e|e
    · subst k; rw [Function.update_self]; exact hh.1.2
    · rw [Function.update_of_ne (show k ≠ j by rintro rfl; exact hj e)]
      exact hh.2 k e

theorem inspect [Fintype J] (f : J → Tag m)
    (hk : ∀ v : J → Bool, q i b (add P (allAnswers f v))) :
    q i (Fintype.card J + b) P := by
  rw [←Finset.card_univ]
  exact h.collect Finset.univ f
    (fun v => h.infer (fun hh => ⟨hh.1,fun j => hh.2 j (Finset.mem_univ _)⟩) (hk v))

theorem branch (p : Tag m) (Q : Claim m)
    (he : ∀ {K : Type} [Field K] (W : Cells m K), Tag.trueAt W p ↔ Q K W)
    (hy : q i b (add P Q)) (hn : q i b (add P (fun K _ W => ¬Q K W))) :
    q i (1+b) P := by
  apply h.ask p
  intro v
  cases v
  · exact h.infer (fun hh => ⟨hh.1,fun e => Bool.false_ne_true
      (hh.2.mpr ((he _).mpr e))⟩) hn
  · exact h.infer (fun hh => ⟨hh.1,(he _).mp (hh.2.mp rfl)⟩) hy

end Rules
end Rank2.Expose.Play

