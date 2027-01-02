import NR53.LadderDetour

/-! All axes of a part which stays narrow are released together. Its old level is below two, so no member is excluded by the protection rule. -/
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

theorem parent_of_child (a : w.afterHubs.ofAxis i = w.afterHubs.ofAxis j) :
    w.parts.ofAxis i = w.parts.ofAxis j := by
  rw [← w.hub_part i,← w.hub_part j]
  exact congrArg (fun t => w.parts.ofAxis (w.peel.hubs.hub t)) a

theorem sole_cold (h : w.guide.stage.level i ≠ 2) (a : w.guide.active i)
    (b : w.guide.active j) (d : w.parts.ofAxis j = w.parts.ofAxis i) : j = i := by
  have y : w.guide.stage.pin j = w.guide.stage.pin i := congrArg Subtype.val d
  have l : w.guide.stage.level j ≠ 2 := by
    rwa [← w.guide.stage.common j,y,w.guide.stage.common]
  exact (w.low_active b l).2.symm.trans (y.trans (w.low_active a h).2)

include nextLook
theorem narrow_access (e : ¬nextLook.res.full (w.afterHubs.ofAxis i)) :
    ∀ j ∈ w.nextSet ρ Z N, w.afterHubs.ofAxis i = w.afterHubs.ofAxis j →
      i ∈ w.nextSet ρ Z N ∧ ¬w.fixedOld i := by
  have h := mt (w.grows nextLook i) (mt (nextLook.guide.hot i).mp e)
  intro j u t
  refine ⟨?_,fun v => h v.1⟩
  unfold nextSet at u ⊢
  split_ifs at u ⊢
  · have d := w.parent_of_child t
    obtain ⟨a,f,r,y⟩ := u.1
    have v := y.trans d.symm
    exact ⟨⟨a,f,r,v⟩,fun l => (w.sole_cold h l f v) ▸ r⟩
  exact Set.mem_univ _

end Look
end NR53.Front
