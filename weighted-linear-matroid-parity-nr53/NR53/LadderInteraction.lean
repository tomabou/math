import NR53.LadderLate
import NR53.ReserveInvite
import NR53.ReserveSignals
import NR53.ReserveSignalCost
import NR53.ReserveBeat

/-! Rank release adds every newly eligible positive-rate coordinate to its own list. The measured lengths depend only on actual list insertions. -/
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

theorem Watches.empty (u : Delayed.Desk F w.peel.Tops (Fin n)) :
    w.Watches ∅ u emptySides := by
  intro b
  have y : sideAt emptySides b = blank := by cases b <;> rfl
  rw [y]
  exact ⟨blank_exact,fun _ h => by simp [Reserve.hit,Reserve.blank] at h,fun i h => False.elim h.1⟩

theorem Watches.forward (q₀ : w.Watches L u sₐ) (f : Delayed.Good V L w.fixedOld u)
    (h : Delayed.Chain w.afterHubs L w.fixedOld u v t) : w.Watches L v sₐ :=
  fun c => (q₀ c).forward f h

theorem Watches.invite (q₀ : w.Watches L u sₐ) (e : Enlarges L L' d₁)
    (h : ∀ j, occurs d₁ j → j < n) :
    w.Watches L' u (Reserve.invite (setup x n β) sₐ d₁) := by
  intro c
  rw [invite_at]
  refine (q₀ c).more ?_ h
  intro i
  have f : decide (i.val < x.1.1.1.1.1.2) = w.dye i :=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,w.side_of_row])
  rw [selected_iff]
  change i ∈ L' ∧ w.guide.velocity i = 1 ∧ w.dye i = c ↔
    (i ∈ L ∧ w.guide.velocity i = 1 ∧ w.dye i = c) ∨
    occurs d₁ i.val ∧ rateAt (contact x) i.val = 1 ∧ decide (i.val < x.1.1.1.1.1.2) = c
  rw [f,w.view.speed,e i]
  tauto

omit w in
theorem rank_valid (p₀ : occurs (rankBin x n β rₐ N) m) : m < n := by
  rw [rankBin,calendar,bins_own] at p₀
  exact p₀.1

theorem Watches.length (q₀ : w.Watches L u sₐ) : sideLen sₐ ≤ 2*n :=
  (Nat.add_le_add (q₀ true).size (q₀ false).size).trans_eq (two_mul _).symm

end

/-! Preservation of priority and earliest-parent information by the two scans for a single newly published direction. -/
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

def stillLate (L : Set (Fin n)) (v : Delayed.Desk F w.peel.Tops (Fin n)) (i : Fin n) :=
  #(sleeping w.afterHubs (w.lateSet L (!w.dye i)) v)

theorem still_le : w.stillLate L v i ≤ n := by
  unfold stillLate
  exact le_trans (card_le_univ _) (by simp)

theorem watching_signals (h : w.Watches L v sₐ) (q : w.Account d β L v z_b b' V)
    (p : pₐ.1 = setup x n β) :
    w.Watches L v (signals z_b pₐ r_b i.val uₐ sₐ).2 ∧
      (pruned z_b pₐ.1 sₐ i.val).1.1 ≤ w.stillLate L v i := by
  obtain ⟨g,t⟩ := (h (across (setup x n β) i.val)).trim (w₀:=z_b) q.state
  refine ⟨?_,?_⟩
  · intro a
    simp only [signals,p]
    by_cases c : a = across (setup x n β) i.val
    · rw [c,side_here];exact g
    rw [side_there _ _ _ _ c];exact h _
  rw [p]
  unfold stillLate
  rw [← w.across_dye i β]
  exact t

theorem new_signals (e : Output π x d) (a : Reserve.Allows L Y₀)
    (q : w.ReadyNow d β L u zₐ b V r_b uₐ) (q' : w.Account d β L v z_b b' V)
    (v₀ : w.Watches L v sₐ) (c : Delayed.Chain w.afterHubs L w.fixedOld u v t)
    (h : ∀ j, v.L.used j ↔ j = i ∨ u.L.used j) :
    let p := policy n x β Y₀
    let d₀ := pruned z_b p.1 sₐ i.val
    let g := signals z_b p r_b i.val uₐ sₐ
    w.ReadyNow d β L v z_b b' V r_b g.1 ∧ w.Watches L v g.2 ∧
    g.1.1.1 ≤ uₐ.1.1 + degree z_b.1.2 (i.val+1) + d₀.1.1 ∧
    d₀.1.1 ≤ w.stillLate L v i := by
  let p := policy n x β Y₀
  let d₀ := pruned z_b p.1 sₐ i.val
  have y := (h i).mpr (.inl rfl)
  obtain ⟨m,n₀⟩ := w.watching_signals (i:=i) (pₐ:=p) (uₐ:=uₐ) (r_b:=r_b) v₀ q' rfl
  obtain ⟨g,l⟩ := broadcast_info (w₀:=z_b) q'.state (w.admission (β:=β) a)
    (q.sound.more c (Set.Subset.refl _)) y r_b d₀.1
  refine ⟨⟨q',g.valid,g.refresh q.good q.complete c (fun j => (h j).mp) ?_⟩,m,l,n₀⟩
  intro j b u r
  rcases w.scan_either e q'.toBuffer y b r with t|t
  · exact .inl t
  apply Or.inr
  have f := m (across (setup x n β) i.val)
  change Watching _ _ _ (sideAt (putSide sₐ (across (setup x n β) i.val) d₀) _) at f
  rw [side_here] at f
  exact f.required j t u

end

/-! When refreshing a list, every removed axis pays for its own test. A charge remains only for axes still dormant and for neighbors in the reservation list. -/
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

def holding (β : ℕ) (u : Inbox) (s : Sides) :=
  pinReserve β u + sideLen s * (β+1)

omit w in
theorem holding_step (p : pₐ.1.2.2.2 = β) (i : ℕ) (t z : ℕ)
    (h : degree z_b.1.2 (i+1)*(β+1) ≤ t)
    (l : (signals z_b pₐ r_b i uₐ sₐ).1.1.1 ≤
      uₐ.1.1 + degree z_b.1.2 (i+1) + (pruned z_b pₐ.1 sₐ i).1.1)
    (k : (pruned z_b pₐ.1 sₐ i).1.1 ≤ z) :
    sideWork pₐ.1 sₐ i + holding β (signals z_b pₐ r_b i uₐ sₐ).1
      (signals z_b pₐ r_b i uₐ sₐ).2 ≤ holding β uₐ sₐ + t + 2*(z*(β+1)) := by
  have a := side_size sₐ (across pₐ.1 i) (pruned z_b pₐ.1 sₐ i)
  have r := congrArg (· * (β+1)) a
  have f := Nat.mul_le_mul_right (β+1) k
  have m₀ := Nat.mul_le_mul_right (β+1) l
  rw [add_mul,add_mul] at m₀ r
  unfold holding pinReserve sideWork
  rw [p]
  simp only [signals] at m₀ ⊢
  omega

theorem signals_size {a₀ : ℕ} (e : Output π x d) (a : Reserve.Allows L Y₀)
    (q : w.ReadyNow d β L u zₐ b V r_b uₐ) (q' : w.Account d β L v z_b b' V)
    (v₀ : w.Watches L v sₐ) (c : Delayed.Chain w.afterHubs L w.fixedOld u v t)
    (h : ∀ j, v.L.used j ↔ j = i ∨ u.L.used j)
    (y : degree z_b.1.2 (i.val+1)*(β+1) ≤ a₀) :
    let p := policy n x β Y₀
    let g := signals z_b p r_b i.val uₐ sₐ
    w.ReadyNow d β L v z_b b' V r_b g.1 ∧ w.Watches L v g.2 ∧
    sideWork p.1 sₐ i.val + holding β g.1 g.2 ≤
      holding β uₐ sₐ + a₀ + 2*(w.stillLate L v i*(β+1)) := by
  obtain ⟨m,n₀,k,r⟩ := w.new_signals e a q q' v₀ c h
  exact ⟨m,n₀,holding_step rfl _ _ _ y k r⟩

end

/-! The proof view of one step distinguishes a priority wake-up from a post without a wake-up. The only remaining scan charge is a count of dormant opposite axes. -/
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

def quietPosts (L : Set (Fin n)) (u : Delayed.Desk F w.peel.Tops (Fin n)) :=
  ∀ i ∈ L, w.afterHubs.permits u.M i → u.L.used i

inductive Interaction (L : Set (Fin n)) (r : Mem ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n)) :
    Delayed.Desk F w.peel.Tops (Fin n) → ℕ → ℕ → Prop where
  | skip : Interaction L r u u 0 0
  | ring {v : Delayed.Desk F w.peel.Tops (Fin n)} {s : ℕ} :
    w.quietPosts L u → w.Ping L r u v s → Interaction L r u v s 0
  | issue {v : Delayed.Desk F w.peel.Tops (Fin n)} {s : ℕ} {i : Fin n} :
    Delayed.Chain w.afterHubs L w.fixedOld u v s → ¬u.L.used i →
    (∀ j, v.L.used j ↔ j = i ∨ u.L.used j) →
    (∀ k, (v.M k).live ↔ (u.M k).live) → Interaction L r u v s (w.stillLate L v i)

theorem Interaction.chain (c : w.Interaction L r_b u v t a) :
    Delayed.Chain w.afterHubs L w.fixedOld u v t := by
  cases c with
  | skip => exact .nil
  | ring _ h => exact Ping.chain w h
  | issue d => exact d

theorem Interaction.bound (c : w.Interaction L r_b u v t a) : a ≤ t*n := by
  cases c with
  | skip => exact Nat.zero_le _
  | ring => exact Nat.zero_le _
  | issue d h y =>
    refine (w.still_le).trans (Nat.le_mul_of_pos_left _ ?_)
    apply Nat.pos_of_ne_zero
    intro f
    subst_vars
    cases d with
    | nil => exact h ((y _).mpr (.inl rfl))

structure Running (d : Alarm.Record) (β : ℕ) (L : Set (Fin n))
    (u : Delayed.Desk F w.peel.Tops (Fin n)) (y : Foyer F) (b : ℕ)
    (V : w.afterHubs.Resolution) (r : Mem ℕ) : Prop where
  now : w.ReadyNow d β L u y.1 b V r y.2.1
  watch : w.Watches L u y.2.2

def pool (n : ℕ) (x : Cabinet F) (β : ℕ) (y : Foyer F) :=
  2*stock n x β y.1 + holding β y.2.1 y.2.2

def earnings (n : ℕ) (x : Cabinet F) (β : ℕ) (y : Foyer F) (A : Posted F (Fin n)) (b : ℕ) :=
  2*spentSoFar n x β y.1.1 A b

def changeBill (β a : ℕ) := 2*(a*(β+1))

end

/-! A posting and its notifications preserve all invariants. The extra scan is amortized against changes in the two list lengths. -/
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

theorem serve_notified (e : Output π x d) (a : Reserve.Allows L Y₀)
    (q : w.Running d β L u yₐ b V r_b)
    (h : w.Serves d β L (policy n x β Y₀) u v yₐ.1 z_b b b' t) :
    let p := policy n x β Y₀
    let y : Foyer F := (z_b,signalAfter p r_b yₐ z_b)
    ∃ r c, b' = b + r ∧ w.Interaction L r_b u v r c ∧
      w.Running d β L v y b' V r_b ∧
      extraSide p yₐ + holding β y.2.1 y.2.2 ≤
        holding β yₐ.2.1 yₐ.2.2 + t + changeBill β c := by
  obtain ⟨r,rfl,c⟩ := h.path
  have v₀ := c.bound q.now.good
  have k := q.now.bound
  have m : w.Account d β L v z_b (b+r) V :=
    ⟨h.result,c.good q.now.good,by omega⟩
  have v₁ := Watches.forward w q.watch q.now.good c
  simp only [signalAfter,extraSide]
  cases h.change with
  | skip l =>
    have j : r = 0 := by omega
    subst r
    simp only [ite_eq_right l]
    exact ⟨0,0,rfl,.skip,⟨⟨m,q.now.sound,q.now.complete⟩,v₁⟩,by omega⟩
  | @post i _ l j y n₀ f =>
    have s := h.act.degree_cost l
    rw [j] at s
    obtain ⟨a₀,b₀,k₀⟩ := w.signals_size e a q.now m v₁ c n₀ s
    simp only [ite_eq_left l,j]
    exact ⟨r,_,rfl,.issue c y n₀ f,⟨a₀,b₀⟩,k₀⟩

end

/-! Correctness and accounting for one controller step. Accounting and output are statements about the same physical transition. -/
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

structure Tick (d : Alarm.Record) (β : ℕ) (L : Set (Fin n))
    (V : w.afterHubs.Resolution) (p : Policy F) (r : Mem ℕ)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (y y' : Foyer F) (b t k a : ℕ) : Prop where
  run : Beat p r y y' t
  action : w.Interaction L r u v k a
  result : w.Running d β L v y' (b+k) V r
  bill : t + pool n x β y' + earnings n x β y u.L b ≤
    pool n x β y + earnings n x β y' v.L (b+k) + changeBill β a

theorem controller (e : Output π x d) (a : Reserve.Allows L Y₀)
    (q : w.Running d β L u yₐ b V r_b) (g₀ : busy yₐ = true) :
    ∃ v y t k c, w.Tick d β L V (policy n x β Y₀) r_b u v yₐ y b t k c := by
  let p := policy n x β Y₀
  by_cases h : yₐ.1.2.1.1 = 0
  · have l : 0 < yₐ.2.1.1.1 := by
      simpa [busy,h,Nat.pos_iff_ne_zero] using g₀
    obtain ⟨v,t,m,z,y⟩ := w.ring q.now l
    refine ⟨v,wakeFront p yₐ,β+1,t,0,⟨?_,.ring (q.now.pending.empty h) m,
      ⟨z,Watches.forward w q.watch q.now.good (Ping.chain w m)⟩,?_⟩⟩
    · rw [Beat,ite_eq_left h]
      exact ⟨l,rfl,rfl⟩
    have m₀ := pin_reserve (β:=β) l
    simp only [pool,earnings,holding,wakeFront,p,policy,setup,changeBill]
    omega
  obtain ⟨v,z,k,t,m⟩ := w.serve e (w.supplied a) q.now.toQueued q.now.good
    (Nat.pos_of_ne_zero h)
  obtain ⟨r,c,rfl,f,o,l⟩ := w.serve_notified e a q m
  refine ⟨v,(z,signalAfter p r_b yₐ z),t+extraSide p yₐ,r,c,⟨?_,f,o,?_⟩⟩
  · rw [Beat,ite_eq_right h]
    exact ⟨t,m.act,rfl,rfl⟩
  have s : t + stock n x β z + spentSoFar n x β yₐ.1.1 u.L b ≤
      stock n x β yₐ.1 + spentSoFar n x β z.1 v.L (b+r) := m.time
  dsimp only at l
  simp only [pool,earnings,p]
  omega

end

end Look

end NR53.Front
