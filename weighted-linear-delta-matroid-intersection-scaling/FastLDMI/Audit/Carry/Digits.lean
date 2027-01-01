import FastLDMI.Audit.DigitSteps.Correct
import FastLDMI.ScalingFinal

/-!
# Rules for propagation through the digit script

The input condition of a refinement call uses the actual previous answer.
The output condition is required only for subroutine receipts with admissible
inputs. No claim about arbitrary replies of a subroutine is used.
-/

namespace FastLDMI.Audit.Carry.Digits
open Scaling Scaling.DigitSteps
set_option maxHeartbeats 140000

variable {X S A B C : Type} {m : ℕ} {P : Routines X S m} {Q : S → Prop}

/-- Precondition on the previous answer supplied to a digit. -/
def Ready (Q : S → Prop) : Block P → Prop
  | .next x _ _ _ => Q x.2
  | _ => True

def Covers (Q : S → Prop) (l : Log P) := ∀ c ∈ l, Ready Q c

theorem Covers.append {u v : Log P} (a : Covers Q u) (b : Covers Q v) : Covers Q (u ++ v) := by
  intro c e
  exact (List.mem_append.mp e).elim (a c) (b c)

theorem embedded (Q : S → Prop) (P : Routines X S m) (l : List Op) :
    Covers Q (embed P l) := by
  intro c e
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
  trivial

theorem guarded (Q : S → Prop) (P : Routines X S m) {f : A → Bool} (c : Code f) (x : A) :
    Covers Q (guardLog P c x) := by
  apply Covers.append (embedded Q P _)
  simp [Covers,Ready]

def Law (Q : S → Prop) {a : Task A B} (s : Script P a) (R : A → Prop) (U : B → Prop) :=
  ∀ ⦃x y l⦄, R x → execute s x y l → U y ∧ Covers Q l

variable {a : Task A B} {b : Task B C} {s : Script P a} {t : Script P b}
  {R : A → Prop} {U : B → Prop} {V : C → Prop}

theorem Law.seq (h : Law Q s R U) (k : Law Q t U V) : Law Q (.seq s t) R V := by
  intro x z l r e
  rw [execute] at e
  obtain ⟨y,i,j,u,v,rfl⟩ := e
  obtain ⟨q,f⟩ := h r u
  obtain ⟨w,g⟩ := k q v
  exact ⟨w,(f.append (by simp [Covers,Ready])).append g⟩

theorem Law.save (h : Law Q s R U) : Law Q (.save s) R (fun x => U x.2) := by
  intro x z l r e
  rw [execute] at e
  obtain ⟨y,i,u,rfl,rfl⟩ := e
  obtain ⟨q,f⟩ := h r u
  exact ⟨q,f.append (by simp [Covers,Ready])⟩

theorem Law.localOp {f : A → B} (c : Code f) (h : ∀ x, R x → U (f x)) :
    Law Q (.localOp c : Script P c.run) R U := by
  intro x z l r e
  rw [execute] at e
  obtain ⟨rfl,rfl⟩ := e
  rw [(eval_spec c x).1]
  exact ⟨h x r,embedded Q P _⟩

theorem Law.loop {f : A → Bool} (c : Code f) {u : Task A A} {z : Script P u}
    (h : Law Q z R R) : Law Q (.loop c z) R R := by
  intro x y l r e
  rw [execute] at e
  induction e with
  | stop => exact ⟨r,guarded Q P _ _⟩
  | step _ one _ ih =>
    obtain ⟨q,a⟩ := h r one
    obtain ⟨w,b⟩ := ih q
    exact ⟨w,((guarded Q P _ _).append a).append b⟩

structure Supplies (Q : S → Prop) (P : Routines X S m) : Prop where
  first : ∀ ⦃x y t⦄, P.first x y t → Q y
  next : ∀ ⦃x y t⦄, Q x.2 → P.next x y t → Q y

theorem Supplies.opening (d : Supplies Q P) : Law Q (.first : Script P P.first)
    (fun _ => True) Q := by
  intro x y l _ e
  rw [execute] at e
  obtain ⟨n,h,rfl⟩ := e
  exact ⟨d.first h,by simp [Covers,Ready]⟩

theorem Supplies.refine (d : Supplies Q P) : Law Q (.next : Script P P.next)
    (fun x => Q x.2) Q := by
  intro x y l r e
  rw [execute] at e
  obtain ⟨n,h,rfl⟩ := e
  exact ⟨d.next r h,by simp [Covers,Ready,r]⟩

end FastLDMI.Audit.Carry.Digits
