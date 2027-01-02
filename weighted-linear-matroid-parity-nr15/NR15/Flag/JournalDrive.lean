import NR15.Flag.JournalDriver

/-! Correctness of the interleaving with the exceptional procedure.
The local procedure sees an exact value on every exceptional input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}
variable {a : Start F X} {f : Program F X} {H : ℕ → Grid F} {s : State F}

def Progress (x : Book F) (e : Bool) (q : ℕ) (G : Grid F) (s : State F) :=
  (∃ v, s.1 = fill x v ∧ Present x v e q) ∧ Ready x e q G s.2

structure Drives (f : Program F X) (a : Start F X) (x : Book F) (H : ℕ → Grid F) : Prop where
  start : ∃ v, a.2.1 = fill x v
  base : a.2.2 = H 0
  follows : ∀ q < depth x, Follows x a.1.2 q (H q) (H (q+1))
  reply : ∀ q < depth x, ∀ (v : Answers F) (G : Grid F), Present x v a.1.2 q →
    Matching x a.1.2 q (H q) G →
    let b := f ((a.1,q),fill x v,G)
    linked x (visit (depth x) a.1.2 q) b.1 ∧ Writes x a.1.2 q (H (q+1)) G b.2

namespace Drives
variable (h : Drives f a x H) (u : Permit x n r c mass)
include h

theorem depth_eq : depth a.2.1 = depth x := by
  obtain ⟨v,e⟩ := h.start
  rw [e]; rfl

include u in
theorem advance (d : q < depth x) (p : Progress x a.1.2 q (H q) s) :
    Progress x a.1.2 (q+1) (H (q+1)) (update f ((a.1,q),s)) := by
  obtain ⟨⟨v,e,b⟩,z⟩ := p
  obtain ⟨y,g⟩ := h.reply _ d _ _ b (z.matching d.le)
  let w := f ((a.1,q),s)
  have c : linked x (visit (depth x) a.1.2 q) w.1 := by
    rw [← e] at y
    exact y
  rw [← e] at g
  let v' := store v (visit (depth x) a.1.2 q) w.1
  have p : Present x v' a.1.2 (q+1) := next b w.1 c
  have k : patch ((a.1,q),s) w = fill x v' := by
    change patched s.1 (visit (depth s.1) a.1.2 q) w.1 = _
    rw [e,patched_fill]; rfl
  refine ⟨⟨_,k,p⟩,?_⟩
  change Ready _ _ _ _ (turn ((patch ((a.1,q),s) w,a.1.2,q),w.2))
  rw [k]
  exact z.advance d u p (h.follows _ d) g

include u

theorem progress (d : q ≤ depth x) : Progress x a.1.2 q (H q) (loop f a q) := by
  induction q with
  | zero =>
    obtain ⟨v,e⟩ := h.start
    exact ⟨⟨v,e,fun _ _ b => False.elim (Nat.not_lt_zero _ b)⟩,
      show Ready x a.1.2 0 (H 0) a.2.2 from h.base.symm ▸ Ready.start x a.1.2 (H 0)⟩
  | succ q ih => exact h.advance u d (ih (by omega))

theorem correct (p : i < (probes x).1) :
    (run f a).2 ((probes x).2 i) = H (depth x) ((probes x).2 i) := by
  rw [run,h.depth_eq]
  exact (h.progress u le_rfl).2.done p

end Drives
end NR15.Flag.Journal
