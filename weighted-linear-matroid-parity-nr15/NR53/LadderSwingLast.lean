import NR53.SwingUnit

/-! Even if the last time has no successor, exact arrays are available. The final carry is paid at most once at the full rectangular price. -/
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
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  {zₐ' z_b' z_c' : Delayed.Desk F w.peel.Tops (Fin n)}
  {K J : Finset (Fin n)}
  {C : ℕ}
variable (whole : w.Entire ρ Z n u v b t)
variable {prog : Code F (RankInput F) (Cursor F)} {cost : ℕ}
  (current : w.Computed prog C d ρ Z rₐ r_b Y₁ r_d Sₐ V u v fₐ b t t' a cost)

open Reserve.Recall
omit w in
theorem table_fallback (x : Cabinet F) (r : RankMap) (β : ℕ) (n : ℕ) :
    tableWork (setup x n β) r ≤ fanWork x.1.1.1.1.1.2 (univ : Finset (Fin n)) := by
  change (∑ j ∈ range n, (Recall.width (setup x n β) r j+1)) ≤ _
  rw [Finset.sum_range]
  apply sum_le_sum
  intro i _
  change (if Recall.inserted (setup x n β) r i.val then
    (if i.val < x.1.1.1.1.1.2 then n else x.1.1.1.1.1.2) else 0) + 1 ≤ _
  unfold Reserve.count
  split_ifs <;> omega

include prep current

theorem last_carried_price :
    carryBill (carryInput x n r_b fₐ) ≤
      3*((n+1)*(logFactor n+1)+(x.1.1.1.1.1.2+1)*(n+1)) := by
  simp only [carryBill,carryInput,w.revealed_rank prep current]
  have a : (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 := rfl
  have u := table_fallback (hopBack x) (mapFor x n fₐ) (logFactor n) n
  rw [a] at u
  have t := u.trans w.all_fans
  have r := w.reveal_bound
  nlinarith

omit prep current w in
theorem step_fee {g₁ : UnitScan F} {n j t c l d : ℕ}
    (e : j ≤ g₁.A*(n+1)) (b : l ≤ g₁.C*t)
    (y : t ≤ 3*((n+1)*(logFactor n+1)+d)) :
    j + (c+l) ≤ c + stepFee g₁ n d := by
  unfold stepFee
  have h := b.trans (Nat.mul_le_mul_left _ y)
  nlinarith [Nat.zero_le (g₁.A*d),Nat.zero_le (g₁.A*(n+1)*logFactor n)]

end

end Look

end NR53.Front
