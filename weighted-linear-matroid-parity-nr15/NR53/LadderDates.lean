import NR53.LadderSetup
import NR53.ReserveArouse

/-! A rank array is only consulted on old active axes. The numerical schedule has the required scope at every rank. -/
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

def Ranks (ρ : Fin n → ℕ) (r : Mem ℕ) :=
  ∀ i, w.guide.active i → r i.val = ρ i ∧ ρ i < n

theorem date_eq (β : ℕ) (i j : Fin n) :
    markAt (setup x n β).1 i.val = markAt (setup x n β).1 j.val ↔
      w.parts.ofAxis i = w.parts.ofAxis j := by
  change markAt (contact x) i.val = markAt (contact x) j.val ↔ _
  rw [w.view.pin,w.view.pin,Fin.val_inj]
  exact (w.endTime.group _ _).symm

theorem dates_group (a : w.Ranks ρ rₐ) (h : N ≤ n) (i : Fin n) (β : ℕ) :
    dates (setup x n β) rₐ n (markAt (setup x n β).1 i.val) < N ↔
      w.parts.ofAxis i ∈ Wedge.Ladder.groups w.parts w.guide.active ρ N := by
  rw [dates_lt h]
  constructor
  · rintro ⟨j,d,m,u,y⟩
    let l : Fin n := ⟨j,d⟩
    have g := (w.setup_old β l).mp m
    exact ⟨l,g,(a l g).1 ▸ (show rₐ l.val < N from u),(w.date_eq β l i).mp y⟩
  · rintro ⟨j,g,q,p⟩
    exact ⟨_,j.isLt,(w.setup_old β j).mpr g,by rwa [(a j g).1],(w.date_eq β j i).mpr p⟩

theorem day_iff (a : w.Ranks ρ rₐ) (h : N ≤ n) (i : Fin n) (β : ℕ) :
    clockOf (setup x n β) rₐ i.val < N ↔ i ∈ w.eligible ρ Z N := by
  unfold clockOf whenTo
  split
  next m =>
    have g := (w.setup_old β i).mp m
    rw [(a i g).1]
    exact ⟨fun d => ⟨⟨i,g,d,rfl⟩,fun _ => d⟩,fun d => d.2 g⟩
  next m =>
    rw [show (setup x n β).2.2.1 = n from rfl,w.dates_group a h i β]
    exact ⟨fun d => ⟨d,fun g => (m ((w.setup_old β i).mpr g)).elim⟩,fun d => d.1⟩

theorem day_le (a : w.Ranks ρ rₐ) (i : Fin n) (β : ℕ) :
    clockOf (setup x n β) rₐ i.val ≤ n := by
  unfold clockOf whenTo
  split
  next m =>
    have g := a i ((w.setup_old β i).mp m)
    exact g.1.trans_le (le_of_lt g.2)
  exact dates_le

end Look
end NR53.Front
