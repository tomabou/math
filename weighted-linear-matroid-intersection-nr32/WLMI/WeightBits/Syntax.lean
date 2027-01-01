import WLMI.WeightBits.Policy
import WLMI.WeightBits.SetupBits
import WLMI.History.Coverage

/-!
# From a syntax bound to the actual executed instructions

Every observed instruction belongs to the syntax tree. This is useful
for discharging all static guards from the compiler trace alone. It
also allows a purely syntactic additive fragment with no operand tests.
-/

noncomputable section
namespace WLMI.WeightBits
open Twin History Journal

variable {X Y Z U : Type} {k b n : ℕ} {P : Instruction → Prop} {c : Twin.Tree} {x : V}

def Atoms (P : Instruction → Prop) : Twin.Tree → Prop
  | .atom a => P a
  | .seq p q | .pair p q => Atoms P p ∧ Atoms P q
  | .branch u p q | .option u p q | .sum u p q | .unwind u p q =>
      Atoms P u ∧ Atoms P p ∧ Atoms P q
  | .table _ p | .alarm _ p => Atoms P p
  | .stream _ p q | .fold _ p q | .repeatUntil _ p q => Atoms P p ∧ Atoms P q

def Seen (P : Instruction → Prop) (j : Journal X) : Prop := ∀ e ∈ j.events, P e.1

namespace Seen

theorem finish (x : X) : Seen P (.done x) := by simp [Seen,events]

theorem delay {f : Unit → Journal X} (n : ℕ) (h : Seen P (f ())) : Seen P (pay n f) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih

theorem next {j : Journal X} {f : X → Journal Y} (h : Seen P j)
    (hf : ∀ x, Seen P (f x)) : Seen P (Journal.bind j f) := by
  induction j with
  | done x => exact hf x
  | tick e g ih =>
    cases e with
    | none => exact ih () h
    | some e =>
      simp only [Seen,Journal.bind,events,List.forall_mem_cons] at h ⊢
      exact ⟨h.1,ih () h.2⟩

theorem alarm {j : Journal X} (n : ℕ) (h : Seen P j) : Seen P (watch n j) := by
  induction n generalizing j with
  | zero => cases j <;> apply delay <;> apply finish
  | succ n ih =>
    cases j with
    | done => apply delay; apply finish
    | tick e f =>
      rw [watch]
      apply delay
      cases e with
      | none => exact ih h
      | some e =>
        simp only [Seen,events,List.forall_mem_cons] at h ⊢
        exact ⟨h.1,ih h.2⟩

theorem tab {f : Fin n → Journal X} (h : ∀ i, Seen P (f i)) : Seen P (fill n f) := by
  induction n with
  | zero => rw [fill]; apply delay; apply finish
  | succ n ih =>
    rw [fill]
    apply delay
    apply (h _).next
    intro y
    apply next (ih (fun i => h i.succ))
    intro; apply finish

theorem series {f : Y → Journal (Z × Y)} (hf : ∀ x, Seen P (f x)) (n : ℕ) (x : Y) :
    Seen P (Journal.stream f n x) := by
  induction n generalizing x with
  | zero => rw [Journal.stream]; apply delay; apply finish
  | succ n ih =>
    rw [Journal.stream]
    apply delay
    apply (hf _).next
    intro y
    apply (ih _).next
    intro; apply finish

theorem down {f : Fin n → Y → Journal Y} (hf : ∀ i x, Seen P (f i x))
    (m : ℕ) (h : m ≤ n) (x : Y) : Seen P (countdown f m h x) := by
  induction m generalizing x with
  | zero => rw [countdown]; apply finish
  | succ m ih =>
    rw [countdown]
    apply delay
    apply (hf _ _).next
    intro; apply ih

theorem unroll {f : U → List U → Y → Journal Y} (hf : ∀ u us x, Seen P (f u us x))
    (l : List U) (x : Y) : Seen P (Journal.unwind f l x) := by
  induction l generalizing x with
  | nil => rw [Journal.unwind]; apply delay; apply finish
  | cons u us ih =>
    rw [Journal.unwind]
    apply delay
    apply (hf _ _ _).next
    exact ih

theorem loop {f : Y → Journal (Y ⊕ Z)} (hf : ∀ x, Seen P (f x)) (n : ℕ) (x : Y) :
    Seen P (repeatLog f n x) := by
  induction n generalizing x with
  | zero => rw [repeatLog]; apply delay; apply finish
  | succ n ih =>
    rw [repeatLog]
    apply delay
    apply (hf _).next
    intro v
    cases v with
    | inl z => exact ih z
    | inr => apply delay; apply finish

end Seen

open Seen in
theorem Atoms.seen (h : Atoms P c) (x : V) : Seen P (observe c x) := by
  induction c generalizing x with
  | atom a =>
    rw [observe]
    apply delay
    simpa [Seen,events] using (show P a from h)
  | seq c a ih ia =>
    rw [Atoms] at h
    rw [observe]
    exact (ih h.1 x).next (ia h.2)
  | pair c a ih ia =>
    rw [Atoms] at h
    rw [observe]
    apply (ih h.1 _).next
    intro
    apply (ia h.2 _).next
    intro; apply delay; apply Seen.finish
  | branch c a b ih ia ib =>
    rw [Atoms] at h
    rw [observe]
    apply (ih h.1 _).next
    intro t
    apply delay
    split
    · exact ia h.2.1 _
    · exact ib h.2.2 _
  | option c a b ih ia ib =>
    rw [Atoms] at h
    rw [observe]
    apply (ih h.1 _).next
    intro t
    apply delay
    cases t.maybe
    · exact ia h.2.1 _
    · exact ib h.2.2 _
  | sum c a b ih ia ib =>
    rw [Atoms] at h
    rw [observe]
    apply (ih h.1 _).next
    intro t
    apply delay
    cases t.out
    · exact ia h.2.1 _
    · exact ib h.2.2 _
  | table n c ih =>
    rw [Atoms] at h
    rw [observe]
    apply Seen.next
    · apply tab; intro; exact ih h _
    · intro; apply Seen.finish
  | stream n a c ia ih =>
    rw [Atoms] at h
    rw [observe]
    apply (ia h.1 _).next
    intro
    apply delay
    apply Seen.next
    · apply series
      intro
      apply (ih h.2 _).next
      intro; apply Seen.finish
    · intro; apply Seen.finish
  | fold n a c ia ih =>
    rw [Atoms] at h
    rw [observe]
    apply delay
    rw [Journal.fold]
    apply (ia h.1 _).next
    intro
    apply down
    intro i z
    exact ih h.2 _
  | unwind a b c ia ib ih =>
    rw [Atoms] at h
    rw [observe]
    apply (ia h.1 _).next
    intro
    apply (ib h.2.1 _).next
    intro
    apply delay
    apply unroll
    intro u us z
    exact ih h.2.2 _
  | repeatUntil n a c ia ih =>
    rw [Atoms] at h
    rw [observe]
    apply (ia h.1 _).next
    intro
    apply delay
    apply Seen.next
    · apply Seen.loop
      intro
      apply (ih h.2 _).next
      intro; apply Seen.finish
    · intro; apply Seen.finish
  | alarm n c ih =>
    rw [Atoms] at h
    rw [observe]
    apply delay
    apply Seen.next
    · apply Seen.alarm; exact ih h _
    · intro; apply Seen.finish

/-- All literal parameters are controlled, including parameters used
only in tests or discards. -/
theorem Within.peaks (h : Within k c) : Atoms (fun a => opPeak a ≤ 2^k) c := by
  induction c with
  | atom a => exact h
  | seq _ _ i j | pair _ _ i j =>
    rw [Within,treePeak,max_le_iff] at h
    exact ⟨i h.1,j h.2⟩
  | branch _ _ _ i j l | option _ _ _ i j l | sum _ _ _ i j l | unwind _ _ _ i j l =>
    rw [Within,treePeak,max_le_iff,max_le_iff] at h
    exact ⟨i h.1,j h.2.1,l h.2.2⟩
  | table _ _ i | alarm _ _ i =>
    rw [Within,treePeak,max_le_iff] at h
    exact i h.2
  | stream _ _ _ i j | fold _ _ _ i j | repeatUntil _ _ _ i j =>
    rw [Within,treePeak,max_le_iff,max_le_iff] at h
    exact ⟨i h.2.1,j h.2.2⟩

theorem Within.observed_peak (h : Within k c) (x : V) :
    ∀ e ∈ (observe c x).events, opPeak e.1 ≤ 2^k := h.peaks.seen x

theorem Within.conditions (h : Within k c) :
    History.Static (policy k) c ∧ Atoms (Static k) c := by
  induction c with
  | atom a => exact ⟨trivial,atom_static h⟩
  | seq _ _ i j | pair _ _ i j =>
    rw [Within,treePeak,max_le_iff] at h
    exact ⟨⟨(i h.1).1,(j h.2).1⟩,(i h.1).2,(j h.2).2⟩
  | branch _ _ _ i j l | option _ _ _ i j l | sum _ _ _ i j l | unwind _ _ _ i j l =>
    rw [Within,treePeak,max_le_iff,max_le_iff] at h
    exact ⟨⟨(i h.1).1,(j h.2.1).1,(l h.2.2).1⟩,(i h.1).2,(j h.2.1).2,(l h.2.2).2⟩
  | table _ _ i | alarm _ _ i =>
    rw [Within,treePeak,max_le_iff] at h
    exact ⟨⟨h.1,(i h.2).1⟩,(i h.2).2⟩
  | stream _ _ _ i j | fold _ _ _ i j | repeatUntil _ _ _ i j =>
    rw [Within,treePeak,max_le_iff,max_le_iff] at h
    exact ⟨⟨h.1,(i h.2.1).1,(j h.2.2).1⟩,(i h.2.1).2,(j h.2.2).2⟩

theorem Within.mono (h : Within b c) (hb : b ≤ k) : Within k c :=
  LE.le.trans h (Nat.pow_le_pow_right (by decide) hb)

theorem Within.checked (h : Within k c)
    (g : ∀ e ∈ (observe c x).events, Guard k e.1 e.2) :
    Checked (policy k) (observe c x).events :=
  fun e he => ⟨h.conditions.2.seen x e he, g e he⟩

theorem additive_checked (h : Atoms (Additive k) c) (x : V) :
    Checked (policy k) (observe c x).events :=
  fun e he => (h.seen x e he).safe e.2

end WLMI.WeightBits
