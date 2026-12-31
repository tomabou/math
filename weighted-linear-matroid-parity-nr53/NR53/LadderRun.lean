import NR53.LadderInteraction
import NR53.ReservePaceBound

/-! An ordered record of the decisions in a single admission window. The trace keeps the states at publication time, so later charging arguments can use the actual sleeping sets. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}

inductive Process (L : Set (Fin n)) (r : Mem ℕ) :
    Delayed.Desk F w.peel.Tops (Fin n) → Delayed.Desk F w.peel.Tops (Fin n) → ℕ → ℕ → Prop where
  | stop {u : Delayed.Desk F w.peel.Tops (Fin n)} :
    u.Done w.afterHubs L → Process L r u u 0 0
  | step {u v z : Delayed.Desk F w.peel.Tops (Fin n)} {s a l b : ℕ} :
    w.Interaction L r u v s a → Process L r v z l b → Process L r u z (s+l) (a+b)

namespace Process
variable (c₀ : w.Process L r_b u v t a)
include c₀

theorem chain : Delayed.Chain w.afterHubs L w.fixedOld u v t := by
  induction c₀ with
  | stop => exact .nil
  | step m _ ih => exact (Interaction.chain w m).trans ih

theorem done : v.Done w.afterHubs L := by
  induction c₀ with
  | stop h => exact h
  | step _ _ ih => exact ih

theorem bound : a ≤ t*n := by
  induction c₀ with
  | stop => exact Nat.zero_le _
  | step m _ ih =>
    rw [Nat.add_mul]
    exact Nat.add_le_add (Interaction.bound w m) ih

end Process

theorem Running.earn (q : w.Running d β L u yₐ b V r_b) :
    earnings n x β yₐ u.L b ≤ 2*ceilingWork n β d.1 :=
  Nat.mul_le_mul_left _ (w.spent_le q.now.toBuffer
    ((Nat.le_add_right ..).trans q.now.bound))

def away (n : ℕ) (x : Cabinet F) (β d : ℕ) (y : Foyer F) (A : Posted F (Fin n)) (b : ℕ) :=
  pool n x β y + (2*ceilingWork n β d - earnings n x β y A b)

end

/-! Termination follows from the remaining number of mathematical moves and the budget still available for scans and stale records. The actual total preserves the finer list charge. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}

omit w in
theorem change_add (β a b : ℕ) : changeBill β (a+b) = changeBill β a + changeBill β b := by
  unfold changeBill
  ring

theorem Tick.decreases (m : w.Tick d β L V pₐ r_b u v yₐ y_b b t k' a)
    (q : w.Running d β L u yₐ b V r_b) :
    Prod.Lex (· < ·) (· < ·)
      (3*n-(b+k'),away n x β d.1 y_b v.L (b+k')) (3*n-b,away n x β d.1 yₐ u.L b) := by
  have h := m.result.now.bound
  by_cases p : k' = 0
  · have r := Interaction.bound w m.action
    rw [p,zero_mul] at r
    have e := m.bill
    have x' := m.run.positive
    have f := Running.earn w m.result
    have y := Running.earn w q
    rw [Nat.eq_zero_of_le_zero r,show changeBill β 0 = 0 by simp [changeBill]] at e
    subst k'
    apply Prod.Lex.right
    unfold away
    omega
  exact Prod.Lex.left _ _ (by omega)

theorem run_to_rest (e : Output π x d) (a : Reserve.Allows L Y₀)
    {u : Delayed.Desk F w.peel.Tops (Fin n)} {yₐ : Foyer F} {b : ℕ}
    (q : w.Running d β L u yₐ b V r_b) :
    ∃ v y t l k c, Pace (policy n x β Y₀) r_b yₐ y l t ∧
      w.Process L r_b u v k c ∧ w.Running d β L v y (b+k) V r_b ∧
      t + pool n x β y + earnings n x β yₐ u.L b ≤
        pool n x β yₐ + earnings n x β y v.L (b+k) + changeBill β c := by
  cases h : busy yₐ with
  | false =>
    have z := h
    simp [busy] at z
    exact ⟨u,yₐ,0,0,0,0,.stop h,.stop (ReadyNow.done w q.now z.1 z.2),q,
      by simp [changeBill]⟩
  | true =>
    obtain ⟨v,y,t,k,c,m⟩ := w.controller e a q h
    obtain ⟨z,s,l,j,r,d',p,x',f,o⟩ := run_to_rest e a m.result
    refine ⟨z,s,t+l,j+1,k+r,c+d',.take m.run p,.step m.action x',?_,?_⟩
    · rw [← Nat.add_assoc]
      exact f
    rw [← Nat.add_assoc b k,change_add]
    have y' := m.bill
    omega
termination_by (3*n-b,away n x β d.1 yₐ u.L b)
decreasing_by exact Tick.decreases w m q

end

/-! All traces constructed by the termination argument fit the computable counter. Execution yields a closed prefix and the amortized inequality without substituting the coarse counter for the running time. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}

theorem public_limit (q : w.Running d β L v y_b (b+k') V r_b)
    (c₀ : w.Process L r_b u v k' a)
    (p : t + pool n x β y_b + earnings n x β yₐ u.L b ≤
        pool n x β yₐ + earnings n x β y_b v.L (b+k') + changeBill β a) :
    t ≤ counter (policy n x β Y₀) d.1 yₐ := by
  have e := Running.earn w q
  have h := q.now.bound
  have z := (Process.bound w c₀).trans (Nat.mul_le_mul_right _ (show k' ≤ 3*n by omega))
  have l := Nat.mul_le_mul_right (β+1) z
  have m : stock n x β yₐ.1 ≤ (yₐ.1.2.1.1+2*n)*(β+1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (w.shelf_le yₐ.1.2.2)) _)
  change t ≤ 2*((yₐ.1.2.1.1+2*n)*(β+1)+ceilingWork n β d.1) +
      holding β yₐ.2.1 yₐ.2.2 + 2*(3*n*n*(β+1))
  unfold pool changeBill at p
  omega

structure ClosedRun (d : Alarm.Record) (β : ℕ) (L : Set (Fin n))
    (V : w.afterHubs.Resolution) (Y : Mem Bool) (r : Mem ℕ)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (y y' : Foyer F) (b t k a : ℕ) : Prop where
  run : EmptyBoth (policy n x β Y) r d.1 y y' t
  history : w.Process L r u v k a
  result : w.Running d β L v y' (b+k) V r
  idle : y'.1.2.1.1 = 0 ∧ y'.2.1.1.1 = 0
  bill : t + pool n x β y' + earnings n x β y u.L b ≤
    pool n x β y + earnings n x β y' v.L (b+k) + changeBill β a

theorem close_rank (e : Output π x d) (a : Reserve.Allows L Y₀)
    (q : w.Running d β L u yₐ b V r_b) :
    ∃ v y t k c, w.ClosedRun d β L V Y₀ r_b u v yₐ y b t k c := by
  obtain ⟨v,y,t,l,k,c,s,h,g,o⟩ := w.run_to_rest e a q
  exact ⟨v,y,t,k,c,⟨⟨l,s,s.length_le.trans (w.public_limit g h o)⟩,h,g,
    by simpa [busy] using s.empty,o⟩⟩

end

end Look

end NR53.Front
