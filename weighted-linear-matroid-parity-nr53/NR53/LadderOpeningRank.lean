import NR53.LadderRevealRank
import NR53.RecallLabels

/-! Use the first active axis of a group as the cutoff. At any strictly smaller rank, the transformed outside entry is the negative of an ordinary contact. -/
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

structure FirstIn (ρ : Fin n → ℕ) (i j : Fin n) : Prop where
  active : w.guide.active j
  same : w.guide.point j = w.guide.point i
  before : w.BeforePart ρ (ρ j) i

theorem same_cluster :
    w.parts.ofAxis i = w.parts.ofAxis j ↔ w.guide.point i = w.guide.point j :=
  Subtype.ext_iff.trans w.guide.joined

theorem first_in (p : w.BeforePart ρ N i)
    (d : w.parts.ofAxis i ∈ Wedge.Ladder.groups w.parts w.guide.active ρ (N+1)) :
    ∃ j, w.FirstIn ρ i j ∧ ρ j = N := by
  obtain ⟨j,h,t,z⟩ := d
  have u : ρ j = N := le_antisymm (Nat.le_of_lt_succ t)
    (le_of_not_gt fun e => p ⟨j,h,e,z⟩)
  exact ⟨j,⟨h,w.same_cluster.mp z,u.symm ▸ p⟩,u⟩

theorem FirstIn.replace (r : w.FirstIn ρ i j) (m : w.parts.ofAxis i = w.parts.ofAxis l) :
    w.FirstIn ρ l j :=
  ⟨r.active,r.same.trans (w.same_cluster.mp m),fun e => r.before (m.symm ▸ e)⟩

theorem FirstIn.apart (r : w.FirstIn ρ i j) (a : w.guide.active l) (t : ρ l < ρ j) :
    w.guide.point l ≠ w.guide.point i :=
  fun e => r.before ⟨l,a,t,w.same_cluster.mpr e⟩

theorem input_contact (h : w.guide.velocity i = 1) : w.oldRow i = eqRow D x.1.1 i := by
  rw [oldRow,Guide.pullRow,(passive_data h).2.2.2,dot_axis]

theorem entry_contact (r : w.FirstIn ρ i j) (h : w.guide.velocity i = 1)
    (a : w.guide.active l) (t : ρ l < ρ j) :
    w.previous l i = -((trimmed D x.1.1.1.2).B *ᵥ w.guide.vec l) i := by
  rw [previous,Guide.outside,of_apply,ite_eq_left (FirstIn.apart w r a t),
    (passive_data h).2.2.2,(trimmed D x.1.1.1.2).form.skew,axis_dot]

end Look
end NR53.Front
