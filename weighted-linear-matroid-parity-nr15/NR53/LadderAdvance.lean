import NR53.LadderRankTransfer
import NR53.ReserveRename
import NR53.LadderNameFresh
import NR53.ReserveRankAction
import NR53.ReserveBinSum

/-! Only the old active axis of the present bin can change the table of parent names. All previously assigned names remain intact. -/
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
variable {r_e : Mem ℕ}

theorem at_active_rank (a : w.Ranks ρ rₐ) (e : w.guide.active i) :
    occurs (rankBin x n β rₐ N) i.val ↔ ρ i = N := by
  rw [at_rank,clockOf,whenTo,ite_eq_left ((w.setup_old β i).mpr e),(a _ e).1]

theorem rank_key (a : w.Ranks ρ rₐ) :
    let j := keyFrom (setup x n β) (rankBin x n β rₐ N)
    j = 0 ∨ ∃ i, w.guide.active i ∧ ρ i = N ∧ j = i.val+1 := by
  rcases key_spec (setup x n β) (rankBin x n β rₐ N) with h|⟨j,m,y,z⟩
  · exact .inl h.1
  let i : Fin n := ⟨j,rank_valid m⟩
  have e := (w.setup_old β i).mp y
  exact .inr ⟨i,e,(w.at_active_rank a e).mp m,z⟩

theorem exact_key (a : w.Ranks ρ rₐ) (f : Function.Injective ρ)
    (l : w.guide.active i) :
    keyFrom (setup x n β) (rankBin x n β rₐ (ρ i)) = i.val+1 := by
  rcases key_spec (setup x n β) (rankBin x n β rₐ (ρ i)) with h|⟨j,m,y,z⟩
  · exact (h.2 _ ((w.at_active_rank a l).mpr rfl) ((w.setup_old β i).mpr l)).elim
  let k : Fin n := ⟨j,rank_valid m⟩
  have e := (w.setup_old β k).mp y
  exact z.trans (congrArg (fun i : Fin n => i.val+1) (f ((w.at_active_rank a e).mp m)))

theorem keep_time (h : Delayed.Chain w.afterHubs L w.fixedOld u v t)
    (f : Fresh u.L u.order u.next) (q : w.Leader u.L u.order i j) :
    w.Leader v.L v.order i j ∧ v.order j = u.order j := by
  obtain ⟨a,d,e⟩ := h.kept q.1
  refine ⟨Leader.more w ?_ (w.chain_extends h f),e⟩
  refine ⟨q.1,q.2.1,fun k m l => q.2.2 _ m ?_⟩
  rwa [← (h.kept m).2.2,← e]

end

/-! Updating the name table after a rank preserves every earlier entry and establishes the new one, including for an empty bin. -/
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
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}

include g s₀ in
theorem renamed (V : w.afterHubs.Resolution) (r : w.Stops ρ Z N u b)
    (f : Function.Injective ρ) (a : w.Ranks ρ rₐ) (y : w.Names ρ N u r_c)
    (s : w.ShiftsCorrect Sₐ)
    (h : Delayed.Chain w.afterHubs (w.eligible ρ Z (N+1)) w.fixedOld u v t)
    (q : v.Done w.afterHubs (w.eligible ρ Z (N+1)))
    (m : Reserve.Written w.afterHubs oₐ v.L v.order v.next) :
    w.Names ρ (N+1) v
      (Reserve.rename (setup x n β) Sₐ oₐ u.next (rankBin x n β rₐ N) r_c) := by
  have z := (w.state_at g s₀ V r).1
  have e := h.good (w.lift_cut g s₀ z r.done)
  let key := keyFrom (setup x n β) (rankBin x n β rₐ N)
  have holds (j : ℕ) (p : key ≠ 0 → j ≠ key+1) :
      Reserve.rename (setup x n β) Sₐ oₐ u.next (rankBin x n β rₐ N) r_c j = r_c j := by
    unfold Reserve.rename
    split
    · rfl
    next k => exact store_other _ _ (p k)
  refine ⟨(holds 0 (by omega)).trans y.absent,(holds 1 (by omega)).trans y.source,?_⟩
  intro i d j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j) with l|l
  · obtain ⟨v₀,m₀,u₀⟩ := y.first i d l
    obtain ⟨v₁,y₀⟩ := w.keep_time h z.fresh m₀
    refine ⟨v₀,v₁,(holds _ ?_).trans (u₀.trans y₀.symm)⟩
    intro b₀
    obtain ⟨k,_,x₀,t⟩ := (w.rank_key (β:=β) (N:=N) a).resolve_left b₀
    change i.val + 2 ≠ keyFrom _ _ + 1
    rw [t]
    intro m
    have : i = k := Fin.ext (by omega)
    subst k
    omega
  subst N
  obtain ⟨k,p⟩ := (w.cut_window s₀ e q).leader d v.order
  refine ⟨k,p,?_⟩
  simp only [Reserve.rename,w.exact_key a f d,Nat.succ_ne_zero,↓reduceIte,store_same,
    Nat.add_sub_cancel]
  exact w.first_log d s m z.fresh e.fresh h (w.cut_window s₀ z r.done) p

end

/-! Initial cursor and the invariant at bin boundaries. The priority data and parent codes appear as explicit arrays, with mathematical conditions on their entries. -/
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
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}

def rules (n : ℕ) (x : Cabinet F) (β : ℕ) (d : Alarm.Record)
    (r : Mem ℕ) (Y : Mem Bool) (old : Mem ℕ) (S : Shifts F) : Rulebook F :=
  ((setup x n β,shelf x,d.1),r,Y,old,S)

def startCursor (x : Cabinet F) (d : Alarm.Record) : Cursor F :=
  (((fun _ => false),startup x d,Reserve.nil,(fun _ => false)),emptySides,emptyNames)

structure PreparedAt (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (r p base : Mem ℕ) (Y : Mem Bool) (old : Mem ℕ) (S : Shifts F) : Prop where
  ranked : Ranked w.guide ρ
  times : w.Timetable ρ Z
  inj : Function.Injective ρ
  index : w.Ranks ρ r
  rule : w.PriorityRule Y base p
  memo : w.Memorized ρ base old
  shifts : w.ShiftsCorrect S

structure AtCut (d : Alarm.Record) (β : ℕ) (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (N : ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n)) (f : Cursor F) (b : ℕ)
    (V : w.afterHubs.Resolution) : Prop where
  stops : w.Stops ρ Z N u b
  account : w.Account d β (w.eligible ρ Z N) u f.1.2 b V
  mask : Reserve.Allows (w.eligible ρ Z N) f.1.1
  names : w.Names ρ N u f.2.2
  watch : w.Watches (w.eligible ρ Z N) u f.2.1
  empty : f.1.2.2.1.1 = 0

theorem initial_cut (V : w.afterHubs.Resolution) (ρ : Fin n → ℕ)
    (Z : Fin n → Finset w.peel.Free) (d : Alarm.Record) :
    w.AtCut d (logFactor n) ρ Z 0 (Delayed.Desk.init w.afterHubs) (startCursor x d) 0 V := by
  refine ⟨.zero,⟨⟨w.startup_ok d,?_⟩,w.initial_good _ _ _,?_⟩,?_,w.names_empty ..,?_,rfl⟩
  · rw [w.eligible_zero]
    exact ⟨fun _ h => False.elim (Bool.noConfusion h),fun _ h => False.elim h.1⟩
  · simpa using Delayed.due_le w.afterHubs (Delayed.Desk.init w.afterHubs)
  · rw [w.eligible_zero]
    exact fun _ => iff_of_false (Bool.false_ne_true) (fun h => h)
  rw [w.eligible_zero]
  exact Watches.empty w _

end

/-! The final unrestricted bin uses the same two-pass code. All its new axes are stationary, so the second pass has no entries to interpret. -/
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
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}
variable (prep : w.PreparedAt ρ Z rₐ r_b r_e Y₁ r_d Sₐ)

def nextSet (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free) (N : ℕ) :=
  if N < n then w.eligible ρ Z (N+1) else Set.univ

theorem mask_grows (a : w.Ranks ρ rₐ) (h : N ≤ n) :
    Enlarges (w.eligible ρ Z N) (w.nextSet ρ Z N) (rankBin x n β rₐ N) := by
  rcases h.eq_or_lt with rfl|h
  · rw [nextSet,ite_eq_right (lt_irrefl _)]
    exact w.last_rank a
  rw [nextSet,ite_eq_left h]
  exact w.add_rank a h

theorem final_notified (e : Output π x d) (a : w.Ranks ρ rₐ)
    (q : w.Account d β Set.univ u zₐ b V) (r : u.Done w.afterHubs (w.eligible ρ Z n))
    (m : Reserve.Allows (Set.univ : Set (Fin n)) Y₀) :
    w.ReadyNow d β Set.univ u zₐ b V r_b
      (notifyRank zₐ (policy n x β Y₀) r_b Y₁ r_d r_c (rankBin x n β rₐ n)) := by
  let D₀ := rankBin x n β rₐ n
  have f := w.at_direct (zₐ:=zₐ) e q.toBuffer m r_b Y₁ D₀
  have t (i : Fin n) (l : Nominee Set.univ w.fixedOld D₀ (indirect (setup x n β) Y₁) i) :
      False := by
    have g := w.still_day a l.2.2.1
    have v := ((w.indirect_iff _).mp l.2.2.2).1
    omega
  have j : SummaryOK w.afterHubs Set.univ w.fixedOld u r_b
      (directPass zₐ (policy n x β Y₀) r_b Y₁ D₀) D₀
      (indirect (setup x n β) Y₁) (r_c ∘ r_d) :=
    ⟨fun i l => (t i l).elim,fun i l => (t i l).elim⟩
  obtain ⟨l,x₀⟩ := rank_saved (w₀:=zₐ) q.state (w.admission m) f j (w.last_rank a) r
  exact ⟨q,l,x₀⟩

include prep

theorem good_grant (h : N ≤ n) (q : w.AtCut d β ρ Z N u fₐ b V) :
    Delayed.Good V (w.nextSet ρ Z N) w.fixedOld u := by
  rcases h.eq_or_lt with rfl|h
  · rw [nextSet,ite_eq_right (lt_irrefl _)]
    exact w.unrestricted prep.ranked prep.times V q.stops (fun _ e => (prep.index _ e).2)
  rw [nextSet,ite_eq_left h]
  exact w.lift_cut prep.ranked prep.times q.account.good q.stops.done

theorem grant_rank (e : Output π x d) (h : N ≤ n) (q : w.AtCut d β ρ Z N u fₐ b V) :
    w.Running d β (w.nextSet ρ Z N) u
      (batchStart (rules n x β d r_b Y₁ r_d Sₐ) fₐ (rankBin x n β rₐ N)) b V r_b := by
  let D₀ := rankBin x n β rₐ N
  have y := w.mask_grows (Z:=Z) (β:=β) prep.index h
  have u₀ := w.released q.account.toQueued q.account.bound (w.good_grant prep h q) y
  have a := y.mark q.mask
  refine ⟨?_,Watches.invite w q.watch y (fun _ g => rank_valid g)⟩
  change w.ReadyNow d β (w.nextSet ρ Z N) u (enqueue fₐ.1.2 D₀) b V r_b
    (notifyRank (enqueue fₐ.1.2 D₀) (policy n x β (markAll fₐ.1.1 D₀)) r_b Y₁ r_d fₐ.2.2 D₀)
  rcases h.eq_or_lt with rfl|h
  · rw [nextSet,ite_eq_right (lt_irrefl _)] at u₀ a ⊢
    exact w.final_notified e prep.index u₀ q.stops.done a
  rw [nextSet,ite_eq_left h] at u₀ a ⊢
  exact w.next_ready prep.ranked prep.times e q.stops h prep.inj prep.index q.names
    prep.rule prep.memo u₀ a

end

/-! The grant adds a bounded amount of unfinished work per admitted coordinate. End-of-bin cleanup drops spent inbox records at no increase in the potential. -/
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
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}

omit w in
theorem batch_pool (q : ∀ c, Reserve.Exact (sideAt fₐ.2.1 c)) :
    pool n x β (batchStart (rules n x β d r_b Y₁ r_d Sₐ) fₐ d₁) ≤
      pool n x β (noPins fₐ) + 6*(d₁.1*(β+1)) := by
  let c := rules n x β d r_b Y₁ r_d Sₐ
  let r := notifyRank (enqueue fₐ.1.2 d₁) (policyFor c fₐ d₁) r_b Y₁ r_d fₐ.2.2 d₁
  have h : stock n x β (enqueue fₐ.1.2 d₁) = stock n x β fₐ.1.2 + d₁.1*(β+1) :=
    reserve_enqueue (policy n x β (fun _ => false)) _ _
  have g : r.1.1 ≤ 2*d₁.1 := notify_length ..
  have a := Nat.mul_le_mul_right (β+1) g
  have b := Nat.mul_le_mul_right (β+1) (invite_size q (setup x n β) d₁)
  change 2*stock n x β (enqueue fₐ.1.2 d₁) + (r.1.1*(β+1) +
    sideLen (invite (setup x n β) fₐ.2.1 d₁)*(β+1)) ≤
      2*stock n x β fₐ.1.2 + (0*(β+1)+sideLen fₐ.2.1*(β+1)) + _
  rw [Nat.mul_assoc] at a
  rw [add_mul,Nat.mul_assoc] at b
  rw [h,zero_mul]
  omega

omit w in
theorem batch_change (l : yₐ.2.1.1.1 = 0) :
    pool n x β (noPins (batchEnd jₐ fₐ d₁ yₐ)) = pool n x β yₐ := by
  change 2*stock n x β yₐ.1 + (0*(β+1)+sideLen yₐ.2.2*(β+1)) =
    2*stock n x β yₐ.1 + (yₐ.2.1.1.1*(β+1)+sideLen yₐ.2.2*(β+1))
  rw [l]

end

/-! Postcondition for one bin. The bound preserves the number of late tests and the length of newly appended records. -/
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
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}
variable (prep : w.PreparedAt ρ Z rₐ r_b r_e Y₁ r_d Sₐ)

structure Advance (d : Alarm.Record) (β : ℕ) (r p : Mem ℕ) (L : Set (Fin n))
    (V : w.afterHubs.Resolution) (c : Rulebook F) (N : ℕ)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (z z' : Cursor F) (b t k a : ℕ) : Prop where
  run : RankAction c (rankBin x n β r N) z z' t
  history : w.Process L p u v k a
  afterCut : w.Account d β L v z'.1.2 (b+k) V
  mask : Reserve.Allows L z'.1.1
  watch : w.Watches L v z'.2.1
  empty : z'.1.2.2.1.1 = 0
  nextNames : z'.2.2 = Reserve.rename c.1.1 c.2.2.2.2 z'.1.2.1.1.1 u.next
    (rankBin x n β r N) z.2.2
  bill : t + pool n x β (noPins z') + earnings n x β (noPins z) u.L b ≤
    pool n x β (noPins z) + earnings n x β (noPins z') v.L (b+k) +
    changeBill β a + Reserve.allowance c z (rankBin x n β r N) + (v.next-u.next)

include prep

theorem advance_rank (e : Output π x d) (h : N ≤ n) (q : w.AtCut d β ρ Z N u fₐ b V) :
    ∃ v f' t k a, w.Advance d β rₐ r_b (w.nextSet ρ Z N) V
      (rules n x β d r_b Y₁ r_d Sₐ) N u v fₐ f' b t k a := by
  let c := rules n x β d r_b Y₁ r_d Sₐ
  let u' := rankBin x n β rₐ N
  have m := (w.mask_grows (β:=β) prep.index h).mark q.mask
  obtain ⟨v,y,t,k,a,j⟩ := w.close_rank e m (w.grant_rank prep e h q)
  have t₀ : logEnd fₐ.1.2 = u.next := q.account.state.writes.next
  have t₁ : logEnd y.1 = v.next := j.result.now.state.writes.next
  refine ⟨v,batchEnd c fₐ u' y,rankFee c fₐ u' y t,k,a,⟨⟨y,t,j.run,rfl,rfl⟩,
    j.history,j.result.now.toAccount,m,j.result.watch,j.idle.1,?_,?_⟩⟩
  · rw [← t₀];rfl
  rw [batch_change j.idle.2,rankFee,t₀,t₁]
  have r : pool n x β (batchStart c fₐ u') ≤ pool n x β (noPins fₐ) + 6*(u'.1*(β+1)) :=
    batch_pool (fun a => (q.watch a).unique)
  have y₀ : t + pool n x β y + earnings n x β (noPins fₐ) u.L b ≤
      pool n x β (batchStart c fₐ u') +
      earnings n x β (noPins (batchEnd c fₐ u' y)) v.L (b+k) + changeBill β a := j.bill
  change _ ≤ pool n x β (noPins fₐ) + earnings n x β (noPins (batchEnd c fₐ u' y)) v.L (b+k)
      + changeBill β a + (startBill c fₐ u' + u'.1 + 6*(u'.1*(β+1)) + 1) + (v.next-u.next)
  omega

theorem advance_to_cut (q : w.AtCut d β ρ Z N u fₐ b V)
    (r : w.Advance d β rₐ r_b (w.eligible ρ Z (N+1)) V
      (rules n x β d r_b Y₁ r_d Sₐ) N u v fₐ f_b b t k' a) :
    w.AtCut d β ρ Z (N+1) v f_b (b+k') V := by
  have z := Process.chain w r.history
  have j := Process.done w r.history
  refine ⟨q.stops.next z j,r.afterCut,r.mask,?_,r.watch,r.empty⟩
  rw [r.nextNames]
  exact w.renamed prep.ranked prep.times V q.stops prep.inj prep.index q.names
    prep.shifts z j r.afterCut.state.writes

end

end Look

end NR53.Front
