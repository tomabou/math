import WLMI.History.Interpreter

/-!
# Applying a value invariant to a journal

The precondition on an instruction is asked only if that instruction
has run. This is important when a fast trial is interrupted by an alarm.
-/
noncomputable section
namespace WLMI.History
open Twin Model

variable {σ X Y : Type}

def Valid (P : Policy σ) (R : σ → X → Prop) : σ → Journal X → Prop
  | s, .done x => R s x
  | s, .tick none f => Valid P R s (f ())
  | s, .tick (some (a,x)) f => P.Good s x ∧
      (P.Safe a x → ∃ t, P.Ext s 1 t ∧ P.Good t (a.apply x) ∧ Valid P R t (f ()))

def Checked (P : Policy σ) (events : List Event) : Prop :=
  ∀ e ∈ events, P.Safe e.1 e.2

def Recorded (P : Policy σ) (s : σ) (events : List Event) : Prop :=
  ∀ e ∈ events, P.Good s e.2 ∧ P.Good s (e.1.apply e.2)

namespace Valid
variable {P : Policy σ} {R : σ → X → Prop} {S : σ → Y → Prop} {s : σ}
  {j : Journal X}

theorem collect (h : Valid P R s j) (hc : Checked P j.events) :
    ∃ t, P.Ext s j.events.length t ∧ Recorded P t j.events ∧ R t j.erase.eval.1 := by
  induction j generalizing s with
  | done x => exact ⟨s,P.refl s,by simp [Recorded,Journal.events],h⟩
  | tick e f ih =>
    cases e with
    | none => exact ih () h hc
    | some e =>
      rcases e with ⟨a,x⟩
      rw [Valid] at h
      rw [Checked, Journal.events] at hc
      obtain ⟨u,hu,ho,hr⟩ := h.2 (hc (a,x) (List.mem_cons_self ..))
      obtain ⟨t,ht,hl,hv⟩ := ih () hr (fun e he => hc e (List.mem_cons_of_mem _ he))
      refine ⟨t,?_,?_,hv⟩
      · rw [Journal.events, List.length_cons, Nat.add_comm]
        exact P.trans hu ht
      · intro e he
        rw [Journal.events,List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨P.mono ht (P.mono hu h.1), P.mono ht ho⟩
        · exact hl e he

theorem pay {f : Unit → Journal X} (m : ℕ) (h : Valid P R s (f ())) :
    Valid P R s (Journal.pay m f) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih

theorem bind (h : Valid P R s j) {f : X → Journal Y}
    (hf : ∀ {t m x}, P.Ext s m t → R t x → Valid P S t (f x)) :
    Valid P S s (j.bind f) := by
  induction j generalizing s with
  | done x => exact hf (P.refl s) h
  | tick e g ih =>
    cases e with
    | none => exact ih () h hf
    | some e =>
      rcases e with ⟨a,x⟩
      rw [Valid] at h
      rw [Journal.bind,Valid]
      refine ⟨h.1, fun ha => ?_⟩
      obtain ⟨u,hu,ho,hr⟩ := h.2 ha
      exact ⟨u,hu,ho,ih () hr (fun he => hf (P.trans hu he))⟩

def Optional (R : σ → X → Prop) (s : σ) : Option X → Prop
  | .none => True
  | .some x => R s x

theorem watch (h : Valid P R s j) (n : ℕ) :
    Valid P (Optional R) s (j.watch n) := by
  induction n generalizing j s with
  | zero =>
    cases j with
    | done x => exact h
    | tick => exact True.intro
  | succ n ih =>
    cases j with
    | done x => exact h
    | tick e f =>
      cases e with
      | none => exact ih h
      | some e =>
        rcases e with ⟨a,x⟩
        rw [Valid] at h
        rw [Journal.watch]
        apply pay
        rw [Valid]
        refine ⟨h.1, fun ha => ?_⟩
        obtain ⟨u,hu,ho,hr⟩ := h.2 ha
        exact ⟨u,hu,ho,ih hr⟩

end Valid
end WLMI.History
