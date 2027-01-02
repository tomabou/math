import NR53.LadderAdvance
import NR53.ReserveRankAction

/-! The outer trace is indexed by all ordinary ranks and one unrestricted final bin. Its proof projection to the machine loop keeps the complete sequence of cursor updates and charges. -/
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
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}
variable (prep : w.PreparedAt ρ Z rₐ r_b r_e Y₁ r_d Sₐ)

inductive Passage (d : Alarm.Record) (β : ℕ) (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (V : w.afterHubs.Resolution) (r p : Mem ℕ) (c : Rulebook F) :
    ℕ → Delayed.Desk F w.peel.Tops (Fin n) → Cursor F → ℕ → ℕ → ℕ → Prop where
  | init : Passage d β ρ Z V r p c 0 (Delayed.Desk.init w.afterHubs) (startCursor x d) 0 0 0
  | next {N b k t l a m : ℕ} {u v : Delayed.Desk F w.peel.Tops (Fin n)}
      {z z' : Cursor F} :
    N ≤ n → Passage d β ρ Z V r p c N u z b t a →
    w.Advance d β r p (w.nextSet ρ Z N) V c N u v z z' b l k m →
    Passage d β ρ Z V r p c (N+1) v z' (b+k) (t+l) (a+m)

namespace Passage
variable (hist : w.Passage d β ρ Z V rₐ r_b jₐ N u fₐ b t a)
include hist

theorem sequence : Reserve.Sequence jₐ (rankBin x n β rₐ) (startCursor x d) N fₐ t := by
  induction hist with
  | init => exact .init
  | next _ _ m ih => exact .next ih m.run

theorem bill :
    t + pool n x β (noPins fₐ) ≤ pool n x β (noPins (startCursor x d)) +
      earnings n x β (noPins fₐ) u.L b + changeBill β a +
      (∑ j ∈ range N, Reserve.allowance jₐ fₐ (rankBin x n β rₐ j)) + u.next := by
  induction hist with
  | init => simp;omega
  | @next N b k t l a m u v z z' _ _ h ih =>
    have g : ∑ j ∈ range N, Reserve.allowance jₐ z (rankBin x n β rₐ j) ≤
        ∑ j ∈ range N, Reserve.allowance jₐ z' (rankBin x n β rₐ j) :=
      sum_le_sum fun _ _ => Reserve.allowance_le h.run _
    have l₀ := Reserve.allowance_le h.run (rankBin x n β rₐ N)
    have v₀ := (Process.chain w h.history).chronology.1
    have z₀ := h.bill
    rw [sum_range_succ,change_add]
    omega

end Passage

end

/-! Starting with no active directions, the computed cursor reaches each closed prefix and the unrestricted final state. -/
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

include prep

theorem ranked_run (V : w.afterHubs.Resolution) (e : Output π x d) (h : N ≤ n) :
    ∃ u f b t a,
      w.Passage d (logFactor n) ρ Z V rₐ r_b
        (rules n x (logFactor n) d r_b Y₁ r_d Sₐ) N u f b t a ∧
      w.AtCut d (logFactor n) ρ Z N u f b V := by
  induction N with
  | zero => exact ⟨_,_,_,_,_,.init,w.initial_cut V ρ Z d⟩
  | succ N ih =>
    have l : N < n := h
    obtain ⟨u,f,b,t,a,r,m⟩ := ih l.le
    obtain ⟨v,f',j,k,z,q⟩ := w.advance_rank prep e l.le m
    have g := r.next l.le q
    rw [nextSet,ite_eq_left l] at q
    exact ⟨_,_,_,_,_,g,w.advance_to_cut prep m q⟩

theorem all_ranks (V : w.afterHubs.Resolution) (e : Output π x d) :
    ∃ u v f b k t a,
      w.Passage d (logFactor n) ρ Z V rₐ r_b
        (rules n x (logFactor n) d r_b Y₁ r_d Sₐ) (n+1) v f (b+k) t a ∧
      w.Entire ρ Z n u v b k ∧
      w.Account d (logFactor n) Set.univ v f.1.2 (b+k) V := by
  obtain ⟨u,f,b,t,a,r,m⟩ := w.ranked_run prep V e le_rfl
  obtain ⟨v,f',j,k,z,q⟩ := w.advance_rank prep e le_rfl m
  have h := r.next le_rfl q
  rw [nextSet,ite_eq_right (lt_irrefl _)] at q
  exact ⟨u,v,f',b,k,t+j,a+z,h,⟨fun i y => (prep.index i y).2,m.stops,
    Process.chain w q.history,Process.done w q.history⟩,q.afterCut⟩

end

end Look

end NR53.Front
