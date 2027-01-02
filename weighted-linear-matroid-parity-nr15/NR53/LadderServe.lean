import NR53.LadderSubmit
import NR53.LadderRenew
import NR53.ReserveTell
import NR53.ReserveSelectable
import NR53.ReserveTakeCost

/-! During the entire candidate computation both raw and corrected contacts are covered at the time of use. This yields a concrete notification list suitable for driving the next choice. -/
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

theorem inform (e : Output π x d) (m₀ : w.Buffer d β u s₁ b)
    (g₀ : Delayed.Good V L w.fixedOld u)
    (a₀ : i ∈ L) (p₁ : w.afterHubs.permits u.M i) (c₀ : ¬u.L.used i)
    (r : w.Update d β L u v s₁ s₂ b b' (true,i.val,0) r₀) (d₁ : Ids) :
    ∃ t d₂, s₂.2 = allowEntry (setup x n β) s₁.2 i.val ∧
      r₀ = receipt (setup x n β) s₂ i.val t ∧
      Broadcast s₂.2 β i.val s₁.1 s₂.1 t d₁ d₂ ∧
      Released w.afterHubs u.M v.M d₁ d₂ := by
  obtain ⟨t,s,h⟩ := r.step.on rfl
  have g : Reserve.Good s₁.2 := m₀.lists.good ((seed_more ..).good good_base)
  have a : w.ReadyAt s₂.2 i := by rw [s.1];exact w.admitted i β g
  have y := m₀.lists.trans s.more
  have z := w.registered_more s.more g m₀.ready
  refine ⟨t,?_⟩
  have q : ∀ v', Delayed.Chain w.afterHubs L w.fixedOld u v' t → v'.L = u.L →
      Reserve.Covers w.afterData s₂.2 v'.L i (w.afterHubs.ray v'.M i) := by
    intro v' l f
    exact w.registered_trial e y (m₀.reached.trans (l.mono (Set.subset_univ _)))
      (by rwa [f]) a
  obtain ⟨d₂,p,u'⟩ := m₀.state.tell r.result.state g₀ a₀ p₁ c₀
    (w.registered_raw e y m₀.reached z a) s.2 q d₁
  exact ⟨d₂,s.1,h,p,u'⟩

end

/-! The controller needs the old velocity map, a per-part list and the currently admitted set. All choices are computed from these and the evolving numerical state. -/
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

structure Supplies (L : Set (Fin n)) (β : ℕ) (p : Reserve.Policy F) : Prop where
  roles : p.1 = setup x n β
  groups : Files w.afterHubs p.2.1
  mask : Allows L p.2.2

structure Queued (d : Alarm.Record) (β : ℕ) (L : Set (Fin n))
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (z : Reserve.Queue F) (b : ℕ) : Prop
    extends w.Buffer d β u z.1 b where
  pending : Obligations w.afterHubs u L z

def spentSoFar (n : ℕ) (x : Cabinet F) (β : ℕ)
    (s : Station F) (L : Posted F (Fin n)) (b : ℕ) :=
  Reserve.overhead β * creditAt (setup x n β) s.2 L b

inductive Change (p : Reserve.Policy F) (u : Delayed.Desk F w.peel.Tops (Fin n))
    (z : Reserve.Queue F) : Delayed.Desk F w.peel.Tops (Fin n) → Prop where
  | skip : permit z p ≠ true → Change p u z u
  | post {i : Fin n} {v : Delayed.Desk F w.peel.Tops (Fin n)} :
    permit z p = true → Reserve.target z = i.val → ¬u.L.used i →
    (∀ j, v.L.used j ↔ j = i ∨ u.L.used j) →
    (∀ k, (v.M k).live ↔ (u.M k).live) → Change p u z v

structure Serves (d : Alarm.Record) (β : ℕ) (L : Set (Fin n)) (p : Reserve.Policy F)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (z z' : Reserve.Queue F) (b b' t : ℕ) :
    Prop where
  path : ∃ r, b' = b+r ∧ Delayed.Chain w.afterHubs L w.fixedOld u v r
  progress : b < b' ∨ (u = v ∧ z.1 = z'.1 ∧ b = b')
  change : w.Change p u z v
  act : Choose p z z' t
  result : w.Queued d β L v z' b'
  time : t + reserveTime p z' + spentSoFar n x β z.1 u.L b ≤
    reserveTime p z + spentSoFar n x β z'.1 v.L b'

theorem stale (h : w.Supplies L β pₐ) (q : w.Queued d β L u zₐ b)
    (m : 0 < zₐ.2.1.1) (l : permit zₐ pₐ ≠ true) :
    w.Serves d β L pₐ u u zₐ (zₐ.1,rest zₐ pₐ) b b (popFee zₐ pₐ) := by
  have v : Implements w.afterHubs zₐ.1.1 pₐ.1.2.2.2 u := by rw [h.roles];exact q.state
  refine ⟨⟨0,rfl,.nil⟩,Or.inr ⟨rfl,rfl,rfl⟩,.skip l,.discard (Bool.eq_false_iff.mpr l),
    ⟨q.toBuffer,discard_ok (p₀:=pₐ) v h.groups m q.pending h.mask l⟩,?_⟩
  rw [reserve_step (p₀:=pₐ) (w₀:=zₐ) v m (by rw [h.roles];rfl)]

end

/-! A nonempty queue always has a legal deterministic next iteration. Its expense is controlled by the increase of the published degree credit and the decrease of the stack credit. -/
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

theorem serve (e : Output π x d) (h : w.Supplies L β pₐ) (q : w.Queued d β L u zₐ b)
    (g₀ : Delayed.Good V L w.fixedOld u) (m : 0 < zₐ.2.1.1) :
    ∃ v z' b' t, w.Serves d β L pₐ u v zₐ z' b b' t := by
  by_cases v₀ : permit zₐ pₐ = true
  case neg => exact ⟨_,_,_,_,w.stale h q m v₀⟩
  have r : Implements w.afterHubs zₐ.1.1 pₐ.1.2.2.2 u := by rw [h.roles];exact q.state
  obtain ⟨i,u₀,a,p,c⟩ := (permit_iff (w₀:=zₐ) (p₀:=pₐ) r h.mask).mp v₀
  obtain ⟨v,s,b',t,j,g,same⟩ := w.submit e q.toBuffer g₀ a p c
  obtain ⟨l,d₂,o,y,f,k⟩ := w.inform e q.toBuffer g₀ a p c j (rest zₐ pₐ).1
  have z : Replied pₐ.1 zₐ.1 (Reserve.target zₐ) (rest zₐ pₐ).1 s d₂ l := by
    rw [u₀,h.roles];exact ⟨o,f⟩
  obtain ⟨r₀,m₀,b₀,l'⟩ := j.path
  refine ⟨v,(s,d₂,(rest zₐ pₐ).2),b',_,⟨r₀,b₀,l'⟩,Or.inl (by omega),.post v₀ u₀ c g same,.send v₀ z,⟨j.result,?_⟩,?_⟩
  · exact send_ok (p₀:=pₐ) (w₀:=zₐ) r h.groups m q.pending i u₀ s g k
  have a₁ := reserve_reply r m (by rw [h.roles];rfl) z
  have a₂ := Nat.mul_le_mul_left (Reserve.overhead β) j.paid
  rw [Nat.mul_add,y] at a₂
  rw [u₀,h.roles, show (setup x n β).2.2.2=β from rfl] at a₁
  rw [u₀,h.roles]
  simp only [spentSoFar]
  exact (Nat.add_le_add_right a₁ _).trans (by
    rw [Nat.add_assoc,add_comm (Reserve.overhead β * receipt _ _ _ _)]
    exact Nat.add_le_add_left a₂ _)

end

end Look

end NR53.Front
