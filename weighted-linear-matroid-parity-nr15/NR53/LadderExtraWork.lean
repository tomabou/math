import NR53.LadderProbeExtra

/-! The nonuniform inner loops cost at most the insertion fan budget plus one test per axis. -/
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
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  {zₐ' z_b' z_c' : Delayed.Desk F w.peel.Tops (Fin n)}
  {K J : Finset (Fin n)}
  {C : ℕ}
variable (whole : w.Entire ρ Z n u v b t)
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}
variable {p₁' : Pane F} (book : Reserve.Current w.afterHubs p₁' v.L v.order)

include nextLook book
theorem extra_work (β : ℕ) :
    let c := setup (hopBack x) n β
    tableWork c (rankMap c p₁') ≤
      fanWork x.1.1.1.1.1.2 (w.insertions nextLook v.L) + n := by
  let c := setup (hopBack x) n β
  change (∑ j ∈ range n, (Recall.width c (rankMap c p₁') j+1)) ≤ _
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,Finset.sum_range]
  apply Nat.add_le_add_right
  rw [fanWork,insertions,sum_filter]
  refine sum_le_sum fun i _ => ?_
  have b₀ := w.inserted_iff nextLook book i β
  dsimp only at b₀
  simp only [c,Recall.width,b₀]
  change (if i ∈ nextLook.guide.needed v.L then
    (if i.val < x.1.1.1.1.1.2 then n else x.1.1.1.1.1.2) else 0) ≤ _
  unfold Reserve.count
  split_ifs <;> omega

include g s₀ whole
theorem extra_bound (β : ℕ) :
    let c := setup (hopBack x) n β
    tableWork c (rankMap c p₁') ≤ 3*ratePairs n x + n :=
  (w.extra_work nextLook book β).trans
    (Nat.add_le_add_right ((Nat.le_add_left ..).trans
      (w.scan_payment g s₀ nextLook whole)) _)

end Look
end NR53.Front
