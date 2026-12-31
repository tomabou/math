import NR53.LadderDetour

/-! The same-side requirement in a displacement is essential. It allows summation with the smaller rectangular dimension on the correct side. -/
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

omit w in
theorem fan_union (K J : Finset (Fin n)) (m : ℕ) :
    fanWork m (K ∪ J) ≤ fanWork m K + fanWork m J := by
  unfold fanWork
  exact (Nat.le_add_right ..).trans_eq sum_union_inter

theorem pin_fan (h : ∀ i ∈ K, w.dye (w.guide.stage.pin i) = w.dye i) :
    fanWork x.1.1.1.1.1.2 (K.image w.guide.stage.pin) ≤ fanWork x.1.1.1.1.1.2 K := by
  let m := x.1.1.1.1.1.2
  induction K using Finset.induction_on with
  | empty => simp [fanWork]
  | @insert i K l ih =>
    have q := ih (fun j t => h j (mem_insert_of_mem t))
    have a : Reserve.count m n (w.guide.stage.pin i).val = Reserve.count m n i.val := by
      unfold Reserve.count m
      simp only [← w.side_of_row,h i (mem_insert_self ..)]
    rw [image_insert,← singleton_union]
    refine (fan_union ..).trans ?_
    unfold fanWork at *
    rw [sum_singleton,sum_insert l,a]
    exact Nat.add_le_add_left q _

theorem fan_detour (A : Posted F (Fin n)) :
    fanWork x.1.1.1.1.1.2 (univ.filter (w.detour nextLook A)) ≤
      2*(fanWork x.1.1.1.1.1.2 (w.trials A) +
        fanWork x.1.1.1.1.1.2 (w.insertions nextLook A)) +
        fanWork x.1.1.1.1.1.2 (univ.filter (w.expands nextLook)) := by
  let T := w.trials A
  let B := w.insertions nextLook A
  let G := univ.filter (w.expands nextLook)
  let U := (T ∪ G).filter fun i => w.dye (w.guide.stage.pin i) = w.dye i
  have e : univ.filter (w.detour nextLook A) ⊆ (T ∪ B) ∪ U.image w.guide.stage.pin := by
    intro i a
    rcases (mem_filter.mp a).2 with l|l|⟨j,rfl,h,d⟩
    · exact mem_union_left _ (mem_union_left _ l)
    · exact mem_union_left _ (mem_union_right _ l)
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_union.mpr
      (d.imp_right (fun u => mem_filter.mpr ⟨mem_univ _,u⟩)),h⟩,rfl⟩)
  have l : fanWork x.1.1.1.1.1.2 U ≤ fanWork x.1.1.1.1.1.2 (T ∪ G) :=
    sum_le_sum_of_subset (filter_subset ..)
  have g := w.pin_fan (K:=U) (fun _ a => (mem_filter.mp a).2)
  refine (sum_le_sum_of_subset e).trans ((fan_union ..).trans
    ((Nat.add_le_add (fan_union ..) (g.trans (l.trans (fan_union ..)))).trans ?_))
  dsimp only [T,B,G]
  omega

theorem hot_payment (K : Finset (Fin n)) :
    fanWork x.1.1.1.1.1.2 (K.filter (w.expands nextLook)) +
      fanWork x.1.1.1.1.1.2 (K.filter fun i => nextLook.guide.stage.level i ≠ 2) =
    fanWork x.1.1.1.1.1.2 (K.filter fun i => w.guide.stage.level i ≠ 2) := by
  simp only [fanWork,sum_filter,← sum_add_distrib,expands]
  refine sum_congr rfl (fun i _ => ?_)
  have h := w.grows nextLook i
  by_cases e : w.guide.stage.level i = 2
  · simp [e,h e]
  by_cases g : nextLook.guide.stage.level i = 2 <;> simp [e,g]

end Look
end NR53.Front
