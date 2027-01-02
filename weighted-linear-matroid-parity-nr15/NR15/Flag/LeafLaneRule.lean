import NR15.Flag.LeafLane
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
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}


theorem open_time (i : Fin n) :
    (wideAt (contact x) i.val = false ∧
      oldAt (contact x) (w.guide.stage.pin i).val = true) ∧
      0 < (x.2 (w.guide.stage.pin i).val).1 ∧
      (x.2 (w.guide.stage.pin i).val).1 = elapsed x ↔ w.opening (w.parts.ofAxis i) := by
  have act : oldAt (contact x) (w.guide.stage.pin i).val = true ↔
      w.guide.active (w.guide.stage.pin i) := w.setup_old 0 _
  rw [Bool.eq_false_iff,ne_eq,w.wide,act,← w.guide.falls,w.guide.speed,
    w.guide.stage.common,w.guide.stage.fixed]
  change (¬ w.guide.stage.level i = 2 ∧ _) ∧ _ ↔
    w.guide.stage.level (w.guide.stage.pin i) = 1 ∧ _
  rw [w.guide.stage.common]
  have z := w.guide.stage.max i
  have g : (¬ w.guide.stage.level i = 2 ∧
      (if w.guide.stage.level i = 0 then (0:ℤ) else
        if w.guide.stage.level i = 2 then (if w.guide.stage.pin i = w.guide.stage.pin i
          then 1 else -1) else if w.guide.stage.pin i = w.guide.stage.pin i then -1 else 1)
        = -1) ↔ w.guide.stage.level i = 1 := by
    have d : w.guide.stage.level i = 0 ∨ w.guide.stage.level i = 1 ∨ w.guide.stage.level i = 2 := by omega
    rcases d with d|d|d <;> simp [d]
  exact and_congr_left' g

theorem full_flags (i : Fin n) :
    fullFlagsAt x n i.val = true ↔ flagsAt x n i.val = true ∨
      w.opening (w.parts.ofAxis i) ∧ 1 < widthAt w.guide.stage.pin i ∧
        (piles n x (w.peel.pin i)).2.1 = 1 := by
  let c := setup x n (logFactor n)
  let p := tab 0 n (stageKey c)
  let q := (litData (hopBack x).1.1).2.1
  have a (j : Fin n) : p j.val = (w.guide.stage.pin j).val :=
    (tab_in _ _ j.isLt).trans (w.lane_head _ _)
  change tab false n (fun j => if flagsAt x n j then true else
      !wideAt (contact x) j && oldAt (contact x) (p j) &&
      decide (0 < (x.2 (p j)).1) && decide ((x.2 (p j)).1 = elapsed x) &&
      decide (1 < tally n p (p j)) && decide ((x.2 (q j)).2.1 = 1)) i.val = true ↔ _
  rw [tab_in _ _ i.isLt,tally_width a,a,show q i.val = (w.peel.pin i).val from w.lane_child i]
  split
  next y => exact iff_of_true rfl (Or.inl y)
  next y =>
    rw [or_iff_right y,← w.open_time]
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,and_assoc]
    rfl

def vital (i : Fin n) := w.major i ∧
  (1 < widthAt w.guide.stage.pin i → (piles n x (w.peel.pin i)).2.1 ≠ 1)

structure FitsOrder (base : Mem ℕ) : Prop where
  inj : Function.Injective (fun i : Fin n => base i.val)
  bound : ∀ i : Fin n, base i.val < n
  last : ∀ i j : Fin n, w.opening (w.parts.ofAxis i) → w.parts.ofAxis i = w.parts.ofAxis j →
    w.vital i → base i.val ≤ base j.val → w.peel.pin i = w.peel.pin j
  pivot : ∀ i : Fin n, w.opening (w.parts.ofAxis i) → w.vital i →
    w.guide.velocity i = 1 → w.price (w.guide.stage.pin i) = w.price i → w.peel.coeff i ≠ 0 →
    w.peel.pin i = w.peel.pin (w.guide.stage.pin i) ∧
    (w.peel.pin i = w.guide.stage.pin i ∨ base i.val < base (w.guide.stage.pin i).val)


theorem vital_at (q : w.opening (w.parts.ofAxis i)) (f : fullFlagsAt x n i.val ≠ true) :
    w.vital i := by
  rw [ne_eq,w.full_flags] at f
  exact ⟨w.main_at q (fun e => f (.inl e)),fun u t => f (.inr ⟨q,u,t⟩)⟩

theorem full_together (e : w.parts.ofAxis i = w.parts.ofAxis j)
    (s : w.peel.pin i = w.peel.pin j) :
    fullFlagsAt x n i.val = true ↔ fullFlagsAt x n j.val = true := by
  have k : w.guide.stage.pin i = w.guide.stage.pin j := congrArg Subtype.val e
  rw [w.full_flags,w.full_flags,w.flags_together e s,e,s]
  simp only [widthAt,k]

variable {base : Mem ℕ} (o : w.FitsOrder base)
include o

theorem full_priority : w.PriorityRule (fullFlagsAt x n) base (awardAt x n base) := by
  constructor
  · intro i j e f l
    have k : w.afterHubs.ofAxis i = w.afterHubs.ofAxis j := by
      by_cases b : w.opening (w.parts.ofAxis i)
      · exact Subtype.ext (o.last i j b e (w.vital_at b f) l)
      exact (w.same_child b e.symm).symm
    exact ⟨mt (w.full_together e (congrArg Subtype.val k)).mpr f,k⟩
  · intro i j s t h
    rw [w.award_passive _ s,w.award_passive _ t]
    exact h.eq_or_lt.imp_left (fun u => o.inj u)
  intro i a q f t l
  obtain ⟨k,m⟩ := o.pivot _ q (w.vital_at q f) a t l
  refine ⟨Subtype.ext k,?_⟩
  rw [w.award_passive _ a,w.award_eq]
  rcases m with h|h
  · rw [ite_eq_left ⟨w.opening_active q,k.symm.trans h⟩]
    exact (o.bound _).trans_le (Nat.le_add_right _ _)
  split <;> omega

end

end Look

end NR53.Front

