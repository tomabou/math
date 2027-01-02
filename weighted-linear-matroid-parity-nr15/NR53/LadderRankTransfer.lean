import NR53.LadderDirect
import NR53.ReserveDirect
import NR53.LadderHistory
import NR53.LadderStops
import NR53.LadderRemain

/-! Old parent data consist of one source or one earlier active coordinate, with its first-contact certificate. Position zero denotes absence. -/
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
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}

def oldRow := w.guide.pullRow (eqRow D x.1.1)

def formerHit (ρ : Fin n → ℕ) (N : ℕ) (j : Fin n) :=
  w.oldRow j ≠ 0 ∨ ∃ i, w.guide.active i ∧ ρ i < N ∧ w.previous i j ≠ 0

def ParentCode (ρ : Fin n → ℕ) (N : ℕ) (j : Fin n) (k : ℕ) :=
  (k = 1 ∧ w.oldRow j ≠ 0) ∨
  (w.oldRow j = 0 ∧ ∃ i, w.guide.active i ∧ ρ i < N ∧ k = i.val+2 ∧
    w.previous i j ≠ 0 ∧ ∀ l, w.guide.active l → ρ l < ρ i → w.previous l j = 0)

structure Names (ρ : Fin n → ℕ) (N : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n))
    (r : Mem ℕ) : Prop where
  absent : r 0 = 0
  source : r 1 = 1
  first : ∀ i, w.guide.active i → ρ i < N →
    ∃ j, w.Leader u.L u.order i j ∧ r (i.val+2) = u.order j

def Unchanged (u : Delayed.Desk F w.peel.Tops (Fin n)) (i : Fin n) :=
  ∀ t y, Notice w.afterData u.L u.order t y → y ⬝ᵥ w.minus (Skew.axis F i) = y i

theorem former_value (a : w.Unchanged u i) (v₀ : w.guide.velocity i = 1) :
    w.afterData.c i = w.oldRow i := by
  have h := a 1 _ (.inl ⟨rfl,rfl⟩)
  rw [← h]
  exact (w.cross_base (Guide.passive_ax v₀)).trans (dot_axis ..)

theorem former_entry (a : w.Unchanged u i) (h : u.L.used j) :
    (w.afterData.B *ᵥ u.L.v j) i = -(u.L.v j ⬝ᵥ w.current *ᵥ w.minus (Skew.axis F i)) := by
  have l := a _ _ (.inr ⟨j,h,rfl,rfl⟩)
  rw [← l,dotProduct_comm]
  exact w.afterData.form.skew _ _

theorem unlift (d₀ : w.BeforePart ρ N i) (a : w.Unchanged u i)
    (v₀ : w.guide.velocity i = 1) (win : w.Window ρ N u.L)
    (e : Heard w.afterData u.L u.order i) : w.formerHit ρ N i := by
  obtain ⟨t,y,q,r⟩ := e
  rcases q with ⟨_,rfl⟩|⟨j,h,_,rfl⟩
  · exact .inl (by rwa [← w.former_value a v₀])
  rw [w.former_entry a h,w.cross (w.before_apart d₀ (win.room _ h))
    (Guide.passive_ax v₀)] at r
  apply Or.inr
  by_contra p
  apply r
  rw [neg_eq_zero,dotProduct]
  apply sum_eq_zero
  intro k _
  by_cases f : w.project (u.L.v j) k = 0
  · rw [f,zero_mul]
  have z := w.earlier_only (win.room _ h) f
  have g : w.previous k i = 0 := by_contra fun b => p ⟨k,z.1,z.2,b⟩
  rw [show (w.previous *ᵥ Skew.axis F i) k = w.previous k i from dot_axis ..,g,mul_zero]

end

/-! When a passive axis is admitted, its entire former part was absent from the preceding prefix. In an opening, the unique former active pivot is in the same bin. -/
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
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}

def Newcomer (ρ : Fin n → ℕ) (N : ℕ) (Y : Mem Bool) (j : Fin n) :=
  w.BeforePart ρ N j ∧ w.parts.ofAxis j ∈ Wedge.Ladder.groups w.parts w.guide.active ρ (N+1) ∧
    w.guide.velocity j = 1 ∧ Y j.val ≠ true

theorem newcomer_iff (a : w.Ranks ρ rₐ) (h : N < n) :
    Nominee (w.eligible ρ Z (N+1)) w.fixedOld (rankBin x n β rₐ N)
        (indirect (setup x n β) Y₁) i ↔ w.Newcomer ρ N Y₁ i := by
  rw [Nominee,w.indirect_iff,at_rank]
  constructor
  · rintro ⟨l,_,t,g,e⟩
    refine ⟨fun f => ?_,l.1,g,e⟩
    have v : i ∈ w.eligible ρ Z N := ⟨f,fun d => by
      have := (w.guide.falls i).mpr d;omega⟩
    have m := (w.day_iff a h.le i β).mpr v
    omega
  rintro ⟨l,z,g,e⟩
  have v : ¬w.guide.active i := fun d => by have := (w.guide.falls i).mpr d;omega
  have u₀ : i ∈ w.eligible ρ Z (N+1) := ⟨z,fun t => (v t).elim⟩
  have t := (w.day_iff a h i β).mpr u₀
  have d : ¬clockOf (setup x n β) rₐ i.val < N :=
    fun m => l (((w.day_iff (Z:=Z) a h.le i β).mp m).1)
  exact ⟨u₀,fun m => v m.2,by omega,g,e⟩

theorem newcomer_dark (a : w.Newcomer ρ N Y₁ i)
    (g : Delayed.Good V (w.eligible ρ Z N) w.fixedOld u) :
    ¬(u.M (w.afterHubs.ofAxis i)).live := by
  intro v
  have l := (g.zone.hub _ v).1
  apply a.1
  rw [← w.hub_part i];exact l

theorem pivot_here (a : w.Newcomer ρ N Y₁ i) (g : w.opening (w.parts.ofAxis i))
    (y : w.Ranks ρ rₐ) :
    let j := w.guide.stage.pin i
    w.guide.active j ∧ ¬w.fixedOld j ∧ j ∈ w.eligible ρ Z (N+1) ∧
      occurs (rankBin x n β rₐ N) j.val := by
  obtain ⟨z,b,l,f⟩ := a.2.1
  have e : w.opening (w.parts.ofAxis z) := by rwa [f]
  have q : w.guide.stage.pin i = z := by
    have m : w.parts.hub (w.parts.ofAxis z) = z := w.returns.sole e b
    rw [f] at m
    exact m
  have t : ρ z = N := by
    have r : ¬ρ z < N := fun p => a.1 ⟨z,b,p,f⟩
    omega
  dsimp only
  rw [q]
  refine ⟨b,fun p => w.closed z p.1 e,⟨⟨z,b,l,rfl⟩,fun _ => l⟩,?_⟩
  rw [at_rank,clockOf,whenTo,ite_eq_left ((w.setup_old β z).mpr b),(y _ b).1,t]

end

/-! The main child is a suffix, and a nonzero opening correction is only possible below a directly tested pivot. These two ordering properties suffice for preserving the old maximum. -/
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
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}

structure PriorityRule (Y : Mem Bool) (base r : Mem ℕ) : Prop where
  suffix : ∀ i j, w.parts.ofAxis i = w.parts.ofAxis j →
    Y i.val ≠ true → base i.val ≤ base j.val →
    Y j.val ≠ true ∧ w.afterHubs.ofAxis i = w.afterHubs.ofAxis j
  order : ∀ i j, w.guide.velocity i = 1 → w.guide.velocity j = 1 →
    base i.val ≤ base j.val → i = j ∨ r i.val < r j.val
  shear : ∀ i, w.guide.velocity i = 1 → w.opening (w.parts.ofAxis i) → Y i.val ≠ true →
    w.price (w.guide.stage.pin i) = w.price i → w.peel.coeff i ≠ 0 →
    w.afterHubs.ofAxis i = w.afterHubs.ofAxis (w.guide.stage.pin i) ∧
      r i.val < r (w.guide.stage.pin i).val

structure Memorized (ρ : Fin n → ℕ) (base old : Mem ℕ) : Prop where
  saved : ∀ i N, w.BeforePart ρ N i →
    w.parts.ofAxis i ∈ Wedge.Ladder.groups w.parts w.guide.active ρ (N+1) →
    w.guide.velocity i = 1 → old i.val ≠ 0 → w.ParentCode ρ N i (old i.val)
  largest : ∀ i N, w.BeforePart ρ N i →
    w.parts.ofAxis i ∈ Wedge.Ladder.groups w.parts w.guide.active ρ (N+1) →
    w.guide.velocity i = 1 → w.formerHit ρ N i →
    ∃ j, w.parts.ofAxis i = w.parts.ofAxis j ∧ w.guide.velocity j = 1 ∧
      base i.val ≤ base j.val ∧ old j.val ≠ 0

variable {r_e : Mem ℕ}

theorem maximal_kept (p : w.PriorityRule Y₁ r_e r_b) (s : w.Memorized ρ r_e r_d)
    (m : w.Newcomer ρ N Y₁ i) (l : w.formerHit ρ N i) :
    ∃ j, w.Newcomer ρ N Y₁ j ∧ w.afterHubs.ofAxis i = w.afterHubs.ofAxis j ∧
      (i = j ∨ r_b i.val < r_b j.val) ∧ r_d j.val ≠ 0 := by
  obtain ⟨j,f,v,y,a⟩ := s.largest _ _ m.1 m.2.1 m.2.2.1 l
  obtain ⟨b,h⟩ := p.suffix i j f m.2.2.2 y
  exact ⟨j,⟨fun q => m.1 (f.symm ▸ q),f ▸ m.2.1,v,b⟩,h,p.order i j m.2.2.1 v y,a⟩

end

/-! The translated name of the first old parent is the first real contact of the current prefix, whenever the opening correction vanishes on that axis. -/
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
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}

theorem leader_time (p : w.Leader A σ i j) (q : w.Leader A σ i l) : σ j = σ l := by
  rcases lt_trichotomy (σ j) (σ l) with h|h|h
  · exact (p.2.1 (q.2.2 _ p.1 h)).elim
  · exact h
  exact (q.2.1 (p.2.2 _ q.1 h)).elim

include g s₀ in
theorem name_at (V : w.afterHubs.Resolution) (r : w.Stops ρ Z N u b)
    (f : Function.Injective ρ) (h : w.Names ρ N u r_c)
    (k : w.BeforePart ρ N j) (p : w.guide.velocity j = 1)
    (a : w.guide.active i) (l : ρ i < N)
    (e : ∀ k, w.guide.active k → ρ k < ρ i → w.previous k j = 0)
    (t : w.previous i j ≠ 0) :
    ∃ z, r_c (i.val+2) = u.order z ∧ w.Earliest u.L u.order (w.minus (Skew.axis F j)) z := by
  obtain ⟨u',m,n',b',c,_⟩ := r.earlier (show ρ i + 1 ≤ N from l)
  have d := (w.state_at g s₀ V b').1
  have y := w.cut_window s₀ d b'.done
  obtain ⟨z,q⟩ := y.leader a u.order
  have g' := w.chain_extends c d.fresh
  have x : w.BeforePart ρ (ρ i+1) j := fun h => k (Wedge.Ladder.earlier l h)
  obtain ⟨j',m₀,o⟩ := h.first i a l
  exact ⟨z,o.trans (w.leader_time m₀ (Leader.more w q g')),
    Earliest.more w (y.parent q f x p e t) g'⟩

theorem exact_at (q : w.Unchanged u j) (v₀ : w.guide.velocity j = 1)
    (p : w.oldRow j = 0) (a : w.Earliest u.L u.order (w.minus (Skew.axis F j)) l) :
    First w.afterData u.L u.order j (u.order l) (w.afterData.B *ᵥ u.L.v l) := by
  refine ⟨.inr ⟨l,a.1,rfl,rfl⟩,?_,?_⟩
  · rw [w.former_entry q a.1];exact neg_ne_zero.mpr a.2.1
  intro t y b z
  rcases b with ⟨_,rfl⟩|⟨k,e,rfl,rfl⟩
  · exact (z ((w.former_value q v₀).trans p)).elim
  by_contra! h
  rw [w.former_entry q e,a.2.2 _ e h,neg_zero] at z
  exact z rfl

include g s₀ in
theorem transfer_parent (V : w.afterHubs.Resolution) (r : w.Stops ρ Z N u b)
    (f : Function.Injective ρ) (h : w.Names ρ N u r_c)
    (k : w.BeforePart ρ N j) (p : w.guide.velocity j = 1) (q : w.Unchanged u j)
    (a : w.ParentCode ρ N j m) :
    ∃ y, First w.afterData u.L u.order j (r_c m) y := by
  rcases a with ⟨rfl,v⟩|⟨v,i,a,l,rfl,t,e⟩
  · rw [h.source]
    have d := (w.state_at g s₀ V r).1.frame
    exact ⟨_,.inl ⟨rfl,rfl⟩,by rwa [w.former_value q p],fun _ _ t _ => d.pos t⟩
  obtain ⟨z,b,y⟩ := w.name_at g s₀ V r f h k p a l e t
  rw [b]
  exact ⟨_,w.exact_at q p v y⟩

end

/-! Simultaneous opening can change an inherited contact only if a higher direct event was already found. This includes equal-time cancellations. -/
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
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}
variable {r_e : Mem ℕ}

theorem clear_column (m : w.Newcomer ρ N Y₁ i)
    (p : w.PriorityRule Y₁ r_e r_b) (r : w.Ranks ρ rₐ)
    (q : Delayed.Good V (w.eligible ρ Z N) w.fixedOld u)
    (d : Direct w.afterHubs (w.eligible ρ Z (N+1)) w.fixedOld u r_b
      (rankBin x n β rₐ N) uₐ (indirect (setup x n β) Y₁))
    (f : ¬Hidden w.afterHubs r_b uₐ i) : w.Unchanged u i := by
  intro t y e
  by_cases b : w.opening (w.parts.ofAxis i)
  case neg => rw [w.survives b,dot_axis]
  rw [w.minus_eq,dotProduct_sub,dot_axis,dotProduct_smul,dot_axis]
  by_cases z : w.price (w.guide.stage.pin i) = w.price i
  case neg => rw [ite_eq_right z,zero_smul,sub_zero]
  by_cases l : w.peel.coeff i = 0
  · rw [l,ite_self,zero_smul,sub_zero]
  obtain ⟨a₀,h⟩ := p.shear i m.2.2.1 b m.2.2.2 z l
  obtain ⟨j,c₀,v,k⟩ := w.pivot_here (Z:=Z) (β:=β) m b r
  have g : indirect (setup x n β) Y₁ (w.guide.stage.pin i).val ≠ true := by
    intro y
    have v := ((w.indirect_iff _).mp y).1
    have := (w.guide.falls _).mpr j
    omega
  have a : ¬(u.M (w.afterHubs.ofAxis (w.guide.stage.pin i))).live := by
    rw [← a₀]
    exact w.newcomer_dark m q
  have u₀ : y (w.guide.stage.pin i) = 0 := by
    by_contra u
    exact f ((d.here _ v c₀ k g a _ _ e u).hide (q.frame.pos e).ne' a₀ h)
  rw [u₀,smul_zero,sub_zero]

include g s₀ in
theorem translated_nonzero (V : w.afterHubs.Resolution) (r : w.Stops ρ Z N u b)
    (n₀ : w.Names ρ N u r_c) (a : w.ParentCode ρ N i m) : r_c m ≠ 0 := by
  rcases a with ⟨rfl,_⟩|⟨_,j,h,t,rfl,_⟩
  · rw [n₀.source];omega
  obtain ⟨k,q,l⟩ := n₀.first j h t
  rw [l]
  have := (w.state_at g s₀ V r).1.frame.order _ q.1
  omega

end

/-! An old maximum and first-parent code at the cut determine the second pass. The claim is about the actual prefix at the moment of granting a rank. -/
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
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}
variable {r_e : Mem ℕ}

include g s₀ in
theorem summary_valid (V : w.afterHubs.Resolution) (r : w.Stops ρ Z N u b)
    (h : N < n) (f : Function.Injective ρ) (a : w.Ranks ρ rₐ) (y : w.Names ρ N u r_c)
    (p : w.PriorityRule Y₁ r_e r_b) (s : w.Memorized ρ r_e r_d)
    (t : Direct w.afterHubs (w.eligible ρ Z (N+1)) w.fixedOld u r_b
      (rankBin x n β rₐ N) uₐ (indirect (setup x n β) Y₁)) :
    SummaryOK w.afterHubs (w.eligible ρ Z (N+1)) w.fixedOld u r_b uₐ
      (rankBin x n β rₐ N) (indirect (setup x n β) Y₁) (r_c ∘ r_d) := by
  have q := (w.state_at g s₀ V r).1
  constructor
  · intro i l v z
    have m := (w.newcomer_iff a h).mp l
    have b₀ : r_d i.val ≠ 0 := by
      intro e
      exact z ((congrArg r_c e).trans y.absent)
    exact w.transfer_parent (r_c:=r_c) g s₀ V r f y m.1 m.2.2.1 (w.clear_column m p a q t v)
      (s.saved i N m.1 m.2.1 m.2.2.1 b₀)
  intro i l v _ t₀
  have m := (w.newcomer_iff a h).mp l
  have z := w.unlift m.1 (w.clear_column m p a q t v) m.2.2.1
    (w.cut_window s₀ q r.done) t₀
  obtain ⟨j,m',f,h',b₀⟩ := w.maximal_kept p s m z
  exact ⟨j,(w.newcomer_iff a h).mpr m',f,h',
    w.translated_nonzero (r_c:=r_c) g s₀ V r y (s.saved j N m'.1 m'.2.1 m'.2.2.1 b₀)⟩

include g s₀ in
theorem next_ready (e : Output π x d) (t : w.Stops ρ Z N u b)
    (h : N < n) (f : Function.Injective ρ) (a : w.Ranks ρ rₐ) (y : w.Names ρ N u r_c)
    (p : w.PriorityRule Y₁ r_e r_b) (s : w.Memorized ρ r_e r_d)
    (q : w.Account d β (w.eligible ρ Z (N+1)) u zₐ b V)
    (v : Reserve.Allows (w.eligible ρ Z (N+1)) Y₀) :
    w.ReadyNow d β (w.eligible ρ Z (N+1)) u zₐ b V r_b
      (notifyRank zₐ (policy n x β Y₀) r_b Y₁ r_d r_c (rankBin x n β rₐ N)) := by
  have l := w.at_direct (zₐ:=zₐ) e q.toBuffer v r_b Y₁ (rankBin x n β rₐ N)
  have m := w.summary_valid g s₀ V t h f a y p s l
  obtain ⟨k,u⟩ := rank_saved (w₀:=zₐ) q.state (w.admission v) l m (w.add_rank a h) t.done
  exact ⟨q,k,u⟩

end

end Look

end NR53.Front
