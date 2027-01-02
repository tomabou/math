import NR53.LadderDates
import NR53.LadderArouse
import NR53.ReserveGrants
import NR53.ReserveCollected
import NR53.ReserveDeliverCost
import NR53.ReserveNextPin
import NR53.ReserveGather
import NR53.ReserveHitEvent

/-! Successive buckets grow the grant set exactly. Bucket n contains every axis still excluded at rank n, including the case of no previously active axes. -/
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

def rankBin (x : Cabinet F) (n β : ℕ) (r : Mem ℕ) :=
  calendar (setup x n β) r

omit w in
theorem at_rank (i : Fin n) :
    occurs (rankBin x n β rₐ N) i.val ↔ clockOf (setup x n β) rₐ i.val = N := by
  rw [rankBin,calendar,bins_own]
  exact and_iff_right i.isLt

theorem add_rank (a : w.Ranks ρ rₐ) (h : N < n) :
    Enlarges (w.eligible ρ Z N) (w.eligible ρ Z (N+1)) (rankBin x n β rₐ N) := by
  intro i
  rw [← w.day_iff a (show N+1 ≤ n from h) i β,← w.day_iff a h.le i β,at_rank]
  omega

theorem last_rank (a : w.Ranks ρ rₐ) :
    Enlarges (w.eligible ρ Z n) Set.univ (rankBin x n β rₐ n) := by
  intro i
  rw [← w.day_iff a le_rfl i β,at_rank]
  exact iff_of_true (Set.mem_univ _) (lt_or_eq_of_le (w.day_le a i β))

end

/-! Formerly unreached axes have zero velocity. Every contact with an old active position at the new time is on the positive stop list, including a contact with the source. -/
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

omit w in
theorem approaching {v : Drive F} {t i j : ℕ} (l : j < rows π) (r : i < Alarm.cols π)
    (e : 0 < t) (h : frontSpeed v true j + frontSpeed v false i < 0)
    (q : flow (frontPrice v) (frontSpeed v) t true j +
      flow (frontPrice v) (frontSpeed v) t false i = 0) :
    Touch π (frontPrice v) (frontSpeed v) t j i := by
  refine ⟨l,r,?_,h,q⟩
  simp only [flow,move] at q
  have z := mul_neg_of_pos_of_neg (show (0:ℤ) < t by exact_mod_cast e) h
  rw [mul_add] at z
  rw [mul_comm (t:ℤ),mul_comm (t:ℤ)] at z
  nlinarith

theorem approaches (s : Output π x d) (l : w.dye j = true)
    (h : w.guide.velocity j + w.guide.velocity i < 0) (q : w.price j+w.price i = 0) :
    ∃ r, listed d (directed r j.val i.val) := by
  obtain ⟨g,j₁,u⟩ := w.at_row s.1 l
  obtain ⟨k,i₁,f⟩ := w.at_column s.1 i
  exact (s.2 _ _).mpr (approaching g k w.pos (by rwa [u,f]) (by rwa [j₁,i₁]))

theorem source_approaches (s : Output π x d) (l : w.Placed i z)
    (h : w.guide.velocity i ≤ 0) (e : eqRow w.peel.family (hopBack x).1.1 ⬝ᵥ z ≠ 0) :
    named d x.1.1.1.1.1.2 i.val := by
  obtain ⟨a,b,g⟩ := w.at_base s.1
  obtain ⟨k,m,f⟩ := w.at_column s.1 i
  exact (s.2 _ _).mpr (approaching a k w.pos (by rw [g,f];omega)
    (by rw [b,m];exact Placed.source w l e))

end

/-! For an old axis with nonpositive velocity, any contact with a previously active or newly registered axis is present in the reservation index. -/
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

theorem pair_near (s : Output π x d) (h : More (seed x.1.1.1.1.1.2 d) q τ)
    (a : w.guide.velocity j + w.guide.velocity i < 0)
    (b : w.dye j = true) (e : w.price j + w.price i = 0) :
    Reserve.pair q (j.val+1) (i.val+1) := by
  obtain ⟨z,y⟩ := w.approaches s b a e
  have v := h.pair ((seed_more _ _).good good_base) (seed_hit y)
  rwa [Reserve.first,ite_eq_right ((w.side_of_row j).mp b).ne] at v

theorem near_cover (s : Output π x d) (h : More (seed x.1.1.1.1.1.2 d) q τ)
    (l : w.ReadyAt q j) (r : w.guide.velocity i ≤ 0) (a : w.Placed j z) (b : w.Placed i y)
    (e : z ⬝ᵥ w.current *ᵥ y ≠ 0) : Reserve.pair q (j.val+1) (i.val+1) := by
  obtain ⟨d₀,g⟩ := Placed.touch w a b e
  rcases l with a|a
  · have p := (w.guide.falls _).mpr a
    cases t : w.dye j
    · have f : w.dye i = true := by cases u : w.dye i <;> simp_all
      exact (w.pair_near s h (by omega) f ((add_comm ..).trans g)).flip
    · exact w.pair_near s h (by omega) t g
  apply a
  rw [Reserve.count]
  split
  · exact Nat.succ_lt_succ i.isLt
  next k =>
    have f : w.dye j ≠ true := mt (w.side_of_row j).mp k
    have v : w.dye i = true := by cases u : w.dye i <;> simp_all
    exact Nat.succ_lt_succ ((w.side_of_row i).mp v)

theorem stationary (e : Output π x d) (h : w.Buffer d β u s₁ b)
    (a : w.guide.velocity i ≤ 0) :
    Reserve.Covers w.afterData s₁.2 u.L i (Skew.axis F i) := by
  refine ⟨fun l => ?_,fun j v t => ?_⟩
  · rw [dotProduct_comm] at l
    obtain ⟨k,f⟩ := w.source_approaches e (w.unit_placed i) a l
    have q := h.lists.pair ((seed_more _ _).good good_base) (seed_hit f)
    have r : Reserve.pair s₁.2 0 (i.val+1) := by simpa [Reserve.first] using q
    exact r.2
  exact (w.near_cover e h.lists (h.ready j v) a (w.placed_at h.reached v)
    (w.unit_placed i) (by
      change u.L.v j ⬝ᵥ w.afterData.B *ᵥ Skew.axis F i ≠ 0
      rw [w.afterData.form.skew];exact neg_ne_zero.mpr t)).2

end

/-! At the last cut every newly admitted axis had zero velocity. Its basis contacts are all available with no full registration. -/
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

theorem still_day (a : w.Ranks ρ rₐ) (e : occurs (rankBin x n β rₐ n) i.val) :
    w.guide.velocity i = 0 := by
  have p := (at_rank i).mp e
  have b : i ∉ scope w.guide w.parts ρ n := by
    intro y
    exact (Nat.lt_irrefl n) (by
      have u := (w.day_iff (Z:=fun _ => ∅) a le_rfl i β).mpr y
      rwa [p] at u)
  have t (h : w.guide.active i) := b ⟨⟨i,h,(a _ h).2,rfl⟩,fun _ => (a _ h).2⟩
  rcases w.guide.possible i with q|q|q
  · exact (t ((w.guide.falls i).mp q)).elim
  · exact q
  obtain ⟨l,j,f,g⟩ := w.endTime.toOriented.rises q
  exact (b ⟨⟨j,g,(a _ g).2,f⟩,fun h => (l h).elim⟩).elim

end

/-! The activation notifications are complete for the current confirmed prefix. Enlarging the admission set preserves the numerical and pending invariants. -/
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

structure ReadyNow (d : Alarm.Record) (β : ℕ) (L : Set (Fin n))
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (z : Reserve.Queue F) (b : ℕ)
    (V : w.afterHubs.Resolution) (r : Mem ℕ) (a : Inbox) : Prop
    extends w.Account d β L u z b V where
  sound : Verified w.afterHubs L w.fixedOld u a
  complete : CompleteAt w.afterHubs L w.fixedOld r u a

theorem released {L' : Set (Fin n)} (q : w.Queued d β L u zₐ b)
    (r₀ : b + Delayed.due w.afterHubs u ≤ 3*n)
    (p₀ : Delayed.Good V L' w.fixedOld u) (g₀ : Enlarges L L' d₁) :
    w.Account d β L' u (enqueue zₐ d₁) b V :=
  ⟨⟨q.toBuffer,g₀.enqueued q.pending⟩,p₀,r₀⟩

theorem ReadyNow.done (q : w.ReadyNow d β L u zₐ b V r_b uₐ)
    (m₀ : zₐ.2.1.1 = 0) (y₀ : uₐ.1.1 = 0) : u.Done w.afterHubs L :=
  done_inbox q.good q.pending m₀ q.complete y₀

end

/-! Serving one inbox entry is either a harmless discard or a priority activation. The cost of the header test is paid even on the discard branch. -/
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

def pinReserve (β : ℕ) (a : Inbox) := a.1.1*(β+1)

inductive Ping (L : Set (Fin n)) (r : Mem ℕ)
    (u : Delayed.Desk F w.peel.Tops (Fin n)) :
    Delayed.Desk F w.peel.Tops (Fin n) → ℕ → Prop where
  | skip : Ping L r u u 0
  | take {i : Fin n} {t : ℕ} {z : Fin n → F} : w.Entry L u i t z →
    Highest w.afterHubs L w.fixedOld r u i → Ping L r u (u.wakeAt w.afterHubs i t z) 1

theorem Ping.chain (a : w.Ping L r_b u v t) :
    Delayed.Chain w.afterHubs L w.fixedOld u v t := by
  cases a with
  | skip => exact .nil
  | take a _ => exact .step .nil (.wake a.1 a.2.1 a.2.2.1 a.2.2.2)

omit w in
theorem pin_reserve (e : 0 < uₐ.1.1) :
    (β+1) + pinReserve β (Reserve.later uₐ) = pinReserve β uₐ := by
  unfold pinReserve Reserve.later
  dsimp only
  rw [← pop_size e]
  ring

theorem ring (q : w.ReadyNow d β L u zₐ b V r_b uₐ) (e : 0 < uₐ.1.1) :
    ∃ v t, w.Ping L r_b u v t ∧
      w.ReadyNow d β L v (ringAt zₐ β uₐ) (b+t) V r_b (Reserve.later uₐ) ∧
      stock n x β (ringAt zₐ β uₐ) + spentSoFar n x β zₐ.1 u.L b ≤
        stock n x β zₐ + spentSoFar n x β (ringAt zₐ β uₐ).1 v.L (b+t) := by
  by_cases h : dormant zₐ β (peek uₐ.1) = true
  case neg =>
    rw [ringAt,ite_eq_right h]
    exact ⟨u,0,.skip,⟨q.toAccount,q.sound.later e,q.complete.discard e q.state h⟩,le_rfl⟩
  obtain ⟨i,l,a,m,g,v,y,z,p⟩ := Reserve.priority q.sound q.complete q.good.frame.toBook
    (peek_mem e) q.state h
  have r : w.Entry L u i (firstPin uₐ).2 z := ⟨l,a,v,p⟩
  have k : w.Ping L r_b u (u.wakeAt w.afterHubs i (firstPin uₐ).2 z) 1 := .take r y
  obtain ⟨u',t⟩ := w.arouse_at q.toAccount r
  rw [ringAt,ite_eq_left h,show (firstPin uₐ).1 = i.val from g.symm]
  refine ⟨_,1,k,⟨u', (q.sound.later e).more (Ping.chain w k) (Set.Subset.refl _),
    q.complete.wake e m v (q.good.frame.pos p.issued)⟩,?_⟩
  exact le_trans (Nat.add_le_add_right (Nat.le_add_left ..) _) t

end

/-! The reservation list covers every hit except possibly a positive-rate axis on the opposite side. Protected active axes cannot be used for activation. -/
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

def lateSet (L : Set (Fin n)) (b : Bool) : Set (Fin n) :=
  {i | i ∈ L ∧ w.guide.velocity i = 1 ∧ w.dye i = b}

def Watches (L : Set (Fin n)) (u : Delayed.Desk F w.peel.Tops (Fin n)) (s : Sides) :=
  ∀ b, Watching w.afterHubs (w.lateSet L b) u (sideAt s b)

theorem across_dye (i : Fin n) (β : ℕ) :
    across (setup x n β) i.val = !w.dye i := by
  have h : decide (i.val < x.1.1.1.1.1.2) = w.dye i :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,w.side_of_row])
  exact congrArg (!·) h

theorem admission (a : Reserve.Allows L Y₀) :
    Eligible L w.fixedOld (policy n x β Y₀) := by
  have e (i : Fin n) : Reserve.allowed (policy n x β Y₀) i.val = true ↔ i ∈ L ∧ ¬w.fixedOld i := by
    have g : wideAt (setup x n β).1 i.val = true ↔ w.guide.stage.level i = 2 :=
      (w.view.full i).trans (w.guide.hot i).symm
    change (decide (i.val < n) && Y₀ i.val &&
      !(wideAt (setup x n β).1 i.val && oldAt (setup x n β).1 i.val)) = true ↔ _
    simp [i.isLt,a i,← Bool.not_eq_true,g,w.setup_old,fixedOld]
    tauto
  intro j
  constructor
  · intro p
    have l : j < n := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
      ((Bool.and_eq_true _ _).mp p).1).1
    let i : Fin n := ⟨j,l⟩
    exact ⟨i,((e i).mp p).1,((e i).mp p).2,rfl⟩
  rintro ⟨i,b,c,rfl⟩
  exact (e i).mpr ⟨b,c⟩

theorem scan_either (s : Output π x d) (h : w.Buffer d β u s₁ b) (v : u.L.used j)
    (a : i ∈ L) (p : (w.afterData.B *ᵥ u.L.v j) i ≠ 0) :
    nearby s₁.2 (j.val+1) (i.val+1) ∨ i ∈ w.lateSet L (across (setup x n β) j.val) := by
  have z : u.L.v j ⬝ᵥ w.current *ᵥ Skew.axis F i ≠ 0 := by
    change u.L.v j ⬝ᵥ w.afterData.B *ᵥ Skew.axis F i ≠ 0
    rw [w.afterData.form.skew,axis_dot];exact neg_ne_zero.mpr p
  have y := w.placed_at h.reached v
  by_cases r : w.guide.velocity i ≤ 0
  · exact .inl (w.near_cover s h.lists (h.ready j v) r y (w.unit_placed i) z).1
  have f := w.guide.possible i
  refine .inr ⟨a,by omega,?_⟩
  rw [w.across_dye]
  have t := (Placed.touch w y (w.unit_placed i) z).1
  cases u₀ : w.dye i <;> cases v₀ : w.dye j <;> simp_all

end

end Look

end NR53.Front
