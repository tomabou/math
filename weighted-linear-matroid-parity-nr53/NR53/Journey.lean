import NR53.Inspection
import NR53.NextCost

/-! The bounded pseudocode loop produces a completed sequence of
maximal steps, without a size assumption on the initial horizon. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {s : State F H (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

def hop (x : Packet F) := send x (travel x.1).1 (travel x.1).2

inductive Journey {F : Type} [Field F] [DecidableEq F] {n : ℕ} :
    {U H : Type} → [Fintype U] → {D : Family F (Fin n) U} →
    Hubs D H → Packet F → Packet F → Prop where
  | stop {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Packet F} (r : OnRoot R x.1) (h : x.1.2.2.1 = 0) : Journey R x x
  | step {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x v : Packet F} (w : Inspection R x.1)
      (tail : Journey w.parts (hop x) v) : Journey R x v

theorem Journey.done (j : Journey R x x') : x'.1.2.2.1 = 0 ∧ x'.2.1 = x.2.1 := by
  induction j with
  | stop _ e => exact ⟨e,rfl⟩
  | step _ _ ih => exact ih

theorem rounds_suffice [Fintype H] (k : ℕ) (r : OnRoot R x.1)
    (d : Guarded x.1 n) (b : ∀ w : Inspection R x.1, min x.1.2.2.1 w.balance < k) :
    Journey R x (go^[k] x) := by
  induction k generalizing U H D R x with
  | zero =>
    have z : x.1.2.2.1 = 0 := by
      by_contra! h
      obtain ⟨w⟩ := inspect r d (Nat.pos_of_ne_zero h)
      exact (Nat.not_lt_zero _ (b w))
    exact .stop r z
  | succ k ih =>
    by_cases e : x.1.2.2.1 = 0
    · have q : go x = x := by rw [go,ite_eq_left e]
      rw [Function.iterate_fixed q]
      exact .stop r e
    obtain ⟨w⟩ := inspect r d (Nat.pos_of_ne_zero e)
    have q : go x = hop x := ite_eq_right e
    rw [Function.iterate_succ_apply,q]
    refine .step w (ih w.next w.guards ?_)
    intro a
    have f : a.balance < w.balance := w.decrease a
    have v := w.positive
    have p := w.pos
    have c := b w
    change min (x.1.2.2.1 - (travel x.1).2) a.balance < k
    rw [min_lt_iff] at c ⊢
    rcases c with c|c
    · left; omega
    · right; exact lt_of_lt_of_le f (Nat.le_of_lt_succ c)

theorem complete [Fintype H] (r : OnRoot R x.1) (d : Guarded x.1 n) :
    Journey R x (finish x) := by
  refine rounds_suffice _ r d (fun w => ?_)
  have q : w.balance ≤ 7*n*(n+1) := by
    simpa only [Fintype.card_fin] using
      (show w.balance ≤ 7*Fintype.card (Fin n)*(Fintype.card (Fin n)+1) from Stage.ceiling)
  rw [rounds_eq,r.data.length]
  omega

end NR53.Front
