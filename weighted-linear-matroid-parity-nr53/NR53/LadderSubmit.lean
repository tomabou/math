import NR53.LadderSetup
import NR53.ReserveAdmitCost
import NR53.ReserveAction

/-! The invariant joins the abstract cut, its paid representation and the growing list index. The length parameter counts actual elementary transitions, including all parent links. -/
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

def openStation (x : Data F) (m : ℕ) (d : Alarm.Record) : Station F :=
  (Reserve.initial x,seed m d)

def startup (x : Cabinet F) (d : Alarm.Record) : Station F :=
  openStation (litData (hopBack x).1.1) x.1.1.1.1.1.2 d

structure Buffer (d : Alarm.Record) (β : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n))
    (s : Station F) (b : ℕ) : Prop where
  reached : Delayed.Chain w.afterHubs Set.univ w.fixedOld
    (Delayed.Desk.init w.afterHubs) u b
  state : Reserve.Implements w.afterHubs s.1 β u
  ready : w.ReadyBook s.2 u.L
  lists : More (seed x.1.1.1.1.1.2 d) s.2 (2*orderedCost (setup x n β) u.L)

theorem log_capacity : logFactor (Fintype.card w.peel.Tops) ≤ logFactor n := by
  have l := Fintype.card_le_of_injective w.afterHubs.hub
    (show Function.Injective w.afterHubs.hub from
      (Function.LeftInverse.injective w.afterHubs.own))
  exact logFactor_mono (by simpa using l)

theorem startup_ok (d : Alarm.Record) :
    w.Buffer d (logFactor n) (Delayed.Desk.init w.afterHubs) (startup x d) 0 := by
  refine ⟨.nil,Reserve.init_ok w.next.root.lit w.log_capacity,
    fun _ u => False.elim u,?_⟩
  have v : orderedCost (setup x n (logFactor n)) (Posted.nil : Posted F (Fin n)) = 0 :=
    sum_eq_zero fun _ h => False.elim (issued_mem.mp h)
  simp only [Delayed.Desk.init,v,mul_zero]
  exact More.refl _

theorem ordered_trials (A : Posted F (Fin n)) :
    orderedCost (setup x n β) A = fanWork x.1.1.1.1.1.2 (w.trials A) := by
  rw [orderedCost,fanWork,trials,issued,sum_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  rw [w.setup_count]
  split_ifs <;> tauto

end

/-! Each command is simultaneously a legal mathematical trace, a charged physical run, and a step of the prefix invariant. -/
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

structure Update (d : Alarm.Record) (β : ℕ) (L : Set (Fin n))
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (s₁ s₂ : Station F)
    (b b' : ℕ) (cmd : Reserve.Action) (r : ℕ) : Prop where
  path : ∃ t, 0 < t ∧ b' = b+t ∧ Delayed.Chain w.afterHubs L w.fixedOld u v t
  step : Reserve.Run (setup x n β) s₁ cmd s₂ r
  result : w.Buffer d β v s₂ b'
  paid : creditAt (setup x n β) s₁.2 u.L b + r ≤ creditAt (setup x n β) s₂.2 v.L b'

theorem activated (m₀ : w.Buffer d β u s₁ b)
    (g₀ : Delayed.Good V L w.fixedOld u)
    (e : i ∈ L) (a₀ : ¬w.fixedOld i) (l₀ : ¬(u.M (w.afterHubs.ofAxis i)).live)
    (v₀ : First w.afterData u.L u.order i t z) :
    w.Update d β L u (u.wakeAt w.afterHubs i t z) s₁ (enable s₁ i.val t)
      b (b+1) (false,i.val,t) 1 := by
  have q : Delayed.Move w.afterHubs L w.fixedOld u (u.wakeAt w.afterHubs i t z) :=
    .wake e a₀ l₀ v₀
  exact ⟨⟨1,by decide,rfl,.step .nil q⟩,.wake ..,
    ⟨m₀.reached.step (q.mono (Set.subset_univ _)),m₀.state.wake g₀.frame l₀ v₀,
      m₀.ready,m₀.lists⟩,wake_credit⟩

end

/-! Admission, all parent pulls and publication form a single charged update. No intervening publication or duplicate scan of the same candidate is possible. -/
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

theorem submit (e : Output π x d) (m₀ : w.Buffer d β u s₁ b)
    (g₀ : Delayed.Good V L w.fixedOld u)
    (a₀ : i ∈ L) (p₁ : w.afterHubs.permits u.M i) (c₀ : ¬u.L.used i) :
    ∃ v s₂ b' r, w.Update d β L u v s₁ s₂ b b' (true,i.val,0) r ∧
      (∀ j, v.L.used j ↔ j = i ∨ u.L.used j) ∧
      (∀ k, (v.M k).live ↔ (u.M k).live) := by
  let a := setup x n β
  let q' := allowEntry a s₁.2 i.val
  have z := admit_more a s₁.2 i.val
  have r : Reserve.Good s₁.2 := m₀.lists.good ((seed_more ..).good good_base)
  have h := m₀.lists.trans z
  obtain ⟨v,y,t,c,p,g,d',u',same⟩ := w.publish e h m₀.reached
    (w.registered_more z r m₀.ready) (w.admitted i β r) m₀.state g₀ a₀ p₁ c₀
  have s : Reserve.Submit a s₁ i.val (y,q') t := ⟨rfl,p⟩
  refine ⟨v,(y,q'),b+(t+1),_,⟨⟨t+1,Nat.succ_pos _,rfl,c⟩,.send s,
    ⟨m₀.reached.trans (c.mono (Set.subset_univ _)),g,d',?_⟩,s.credit c₀ u'⟩,u',same⟩
  rw [cost_insert c₀ u',mul_add];exact h

end

end Look

end NR53.Front
