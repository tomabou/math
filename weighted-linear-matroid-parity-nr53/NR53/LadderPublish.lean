import NR53.LadderPaint
import NR53.ReserveAscent
import NR53.ReserveCover

/-! The numerical list test is complete in the actual post-move family, for any reachable prefix. Only the current candidate and previously confirmed axes have to be registered. -/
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

def ReadyBook (q : Reserve.Index) (A : Posted F (Fin n)) :=
  ∀ i, A.used i → w.ReadyAt q i

theorem book_covers (e : Output π x d) (h₀ : More (seed x.1.1.1.1.1.2 d) q τ)
    (g₀ : Delayed.Chain w.afterHubs L w.fixedOld (Delayed.Desk.init w.afterHubs) u b)
    (p₀ : w.ReadyBook q u.L) (y₀ : w.ReadyAt q i) (f : w.Placed i z) :
    Reserve.Covers w.afterData q u.L i z := by
  refine ⟨fun l => ?_,fun j a t => ?_⟩
  · rw [dotProduct_comm] at l
    exact (w.source_covered e h₀ y₀ f l).2
  · exact (w.covered e h₀ y₀ (p₀ _ a) f (w.placed_at g₀ a) t).1

theorem registered_raw (e : Output π x d) (h₀ : More (seed x.1.1.1.1.1.2 d) q τ)
    (g₀ : Delayed.Chain w.afterHubs L w.fixedOld (Delayed.Desk.init w.afterHubs) u b)
    (p₀ : w.ReadyBook q u.L) (y₀ : w.ReadyAt q i) :
    Reserve.Covers w.afterData q u.L i (Skew.axis F i) :=
  w.book_covers e h₀ g₀ p₀ y₀ (w.unit_placed i)

theorem registered_trial (e : Output π x d) (h₀ : More (seed x.1.1.1.1.1.2 d) q τ)
    (g₀ : Delayed.Chain w.afterHubs L w.fixedOld (Delayed.Desk.init w.afterHubs) u b)
    (p₀ : w.ReadyBook q u.L) (y₀ : w.ReadyAt q i) :
    Reserve.Covers w.afterData q u.L i (w.afterHubs.ray u.M i) :=
  w.book_covers e h₀ g₀ p₀ y₀ (w.placed_try g₀ i)

end

/-! A candidate can be fully processed from the current post-move state. Parent moves do not interrupt the candidate, introduce new registrations or invalidate its cached answer. -/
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

theorem publish (e : Output π x d) (h₀ : More (seed x.1.1.1.1.1.2 d) q τ)
    (g₀ : Delayed.Chain w.afterHubs Set.univ w.fixedOld (Delayed.Desk.init w.afterHubs) u b)
    (p₀ : w.ReadyBook q u.L) (y₀ : w.ReadyAt q i)
    (r₀ : Implements w.afterHubs z₀ β u)
    (g₁ : Delayed.Good V L w.fixedOld u)
    (a₀ : i ∈ L) (p₁ : w.afterHubs.permits u.M i) (c₀ : ¬u.L.used i) :
    ∃ v z t, Delayed.Chain w.afterHubs L w.fixedOld u v (t+1) ∧
      DoneAt q β i.val z₀ z t ∧ Implements w.afterHubs z β v ∧
      w.ReadyBook q v.L ∧ (∀ j, v.L.used j ↔ j = i ∨ u.L.used j) ∧
      (∀ k, (v.M k).live ↔ (u.M k).live) := by
  obtain ⟨v,z,t,l,f,h,m,p,c,y,n₀⟩ :=
    r₀.ascend g₁ a₀ p₁ c₀ (w.registered_raw e h₀ g₀ p₀ y₀)
  have r := g₀.trans (l.mono (Set.subset_univ _))
  have g := l.good g₁
  have o : w.ReadyBook q v.L := m.symm ▸ p₀
  obtain ⟨j,s,j'⟩ := h.adds g.frame p y c g.fresh (w.registered_trial e h₀ r o y₀)
  refine ⟨_,_,t,l.step (.issue a₀ p c y s),⟨⟨z,f,rfl⟩,r₀.limit g₁ l⟩,j',?_,?_,?_⟩
  · rintro a (rfl|v)
    · exact y₀
    · exact o _ v
  · intro a
    change a = i ∨ v.L.used a ↔ _
    rw [m]
  · intro k
    refine Iff.trans ?_ (n₀ k)
    simp only [Delayed.Desk.addAt,Delayed.finish]
    split
    next h => exact (g.frame.finish_fuse p y c g.fresh s h).live k
    exact Iff.rfl

end

end Look

end NR53.Front
