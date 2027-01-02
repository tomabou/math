import NR53.LadderLaneShifts
import NR53.LaneCost

/-! Boost an active pivot only if it is a child's center. In the next scan such a center is either nonpassive or the only passive of its part, so this never disturbs the saved maximum. -/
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

variable (base : Mem ℕ)

theorem award_eq (i : Fin n) :
    awardAt x n base i.val = if w.guide.active i ∧ w.peel.pin i = i
      then n + base i.val else base i.val := by
  change tab _ n _ i.val = _
  rw [tab_in _ _ i.isLt,boosted,w.lane_child]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,w.setup_old]
  rfl

theorem award_passive (h : w.guide.velocity i = 1) :
    awardAt x n base i.val = base i.val := by
  have q : ¬ w.guide.active i := by rw [← w.guide.falls,h];decide
  rw [w.award_eq,ite_eq_right (fun b => q b.1)]

theorem one_passive (e : w.guide.stage.level i = 2) (k : w.parts.ofAxis i = w.parts.ofAxis j)
    (a : w.guide.velocity i = 1) (b : w.guide.velocity j = 1) : i = j := by
  have f : w.guide.stage.pin i = w.guide.stage.pin j := congrArg Subtype.val k
  have t : w.guide.stage.level j = 2 := by
    rwa [← w.guide.stage.common j,← f,w.guide.stage.common]
  rw [w.guide.speed,e] at a
  rw [w.guide.speed,t] at b
  simp only [show (2:ℕ) ≠ 0 by decide,ite_false,ite_true] at a b
  split at a <;> split at b <;> omega

include nextLook

theorem pivot_passive (q : w.peel.pin i = i)
    (k : nextLook.parts.ofAxis i = nextLook.parts.ofAxis j)
    (a : nextLook.guide.velocity i = 1) (b : nextLook.guide.velocity j = 1) : i = j := by
  by_cases e : nextLook.guide.stage.level i = 2
  · exact nextLook.one_passive e k a b
  rw [nextLook.guide.speed,w.cold_child nextLook e,q,ite_eq_right e,ite_eq_left rfl] at a
  split at a <;> omega

theorem award_inherit (i j : Fin n)
    (k : nextLook.parts.ofAxis i = nextLook.parts.ofAxis j)
    (a : nextLook.guide.velocity i = 1) (b : nextLook.guide.velocity j = 1)
    (l : awardAt x n base i.val ≤ awardAt x n base j.val) : base i.val ≤ base j.val := by
  rw [w.award_eq,w.award_eq] at l
  by_cases t : w.peel.pin j = j
  · rw [w.pivot_passive nextLook t k.symm b a]
  rw [ite_eq_right (show ¬(w.guide.active j ∧ w.peel.pin j = j) from fun e => t e.2)] at l
  split at l <;> omega

end

/-! The light flag is exactly the halving test on a child of a non-growing part. Histograms count scalar keys, not sets. -/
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

omit w in
theorem tally_width {a : Mem ℕ} {f : Fin n → Fin n}
    (e : ∀ i : Fin n, a i.val = (f i).val) (i : Fin n) :
    tally n a (a i.val) = widthAt f i := by
  rw [tally,Nested.Seats.hist,Nested.Seats.freq,widthAt]
  symm
  apply card_bij (fun j _ => j.val)
  · intro j h
    exact mem_filter.mpr ⟨mem_range.mpr j.isLt,by rw [e,e,(mem_filter.mp h).2]⟩
  · exact fun _ _ _ _ => Fin.ext
  · intro j h
    obtain ⟨g,d⟩ := mem_filter.mp h
    let l : Fin n := ⟨j,mem_range.mp g⟩
    refine ⟨l,mem_filter.mpr ⟨mem_univ _,Fin.ext ?_⟩,rfl⟩
    rw [← e,← e]
    exact d

theorem flags_iff (i : Fin n) :
    flagsAt x n i.val = true ↔ w.guide.stage.level i ≠ 2 ∧
      2*widthAt w.peel.pin i ≤ widthAt w.guide.stage.pin i := by
  let c := setup x n (logFactor n)
  let p := tab 0 n (stageKey c)
  let q := (litData (hopBack x).1.1).2.1
  have a (j : Fin n) : p j.val = (w.guide.stage.pin j).val :=
    (tab_in _ _ j.isLt).trans (w.lane_head _ _)
  change tab false n (fun j => !wideAt (contact x) j &&
    !(decide (tally n p (p j) < 2 * tally n q (q j)))) i.val = true ↔ _
  rw [tab_in _ _ i.isLt,tally_width a,tally_width w.lane_child]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]
  simp only [Bool.eq_false_iff,w.wide,ne_eq]

theorem flags_halved : w.Halved (flagsAt x n) := by
  intro i h
  obtain ⟨a,b⟩ := (w.flags_iff i).mp h
  exact ⟨a,by rwa [mul_comm]⟩

end

/-! Sufficiency of the old-tree order: a child containing more than half the axes comes last, and the old pivot, if needed there, is either its center or higher than every corrected coordinate. -/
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

def major (i : Fin n) :=
  widthAt w.guide.stage.pin i < 2*widthAt w.peel.pin i

structure Conforms (base : Mem ℕ) : Prop where
  inj : Function.Injective (fun i : Fin n => base i.val)
  bound : ∀ i : Fin n, base i.val < n
  last : ∀ i j : Fin n, w.opening (w.parts.ofAxis i) → w.parts.ofAxis i = w.parts.ofAxis j →
    w.major i → base i.val ≤ base j.val → w.peel.pin i = w.peel.pin j
  pivot : ∀ i : Fin n, w.opening (w.parts.ofAxis i) → w.major i →
    w.guide.velocity i = 1 → w.price (w.guide.stage.pin i) = w.price i → w.peel.coeff i ≠ 0 →
    w.peel.pin i = w.peel.pin (w.guide.stage.pin i) ∧
    (w.peel.pin i = w.guide.stage.pin i ∨ base i.val < base (w.guide.stage.pin i).val)

theorem main_at (q : w.opening (w.parts.ofAxis i)) (f : flagsAt x n i.val ≠ true) :
    w.major i := by
  by_contra h
  exact f ((w.flags_iff i).mpr ⟨by rw [w.shortening _ q];decide,le_of_not_gt h⟩)

theorem flags_together (e : w.parts.ofAxis i = w.parts.ofAxis j)
    (s : w.peel.pin i = w.peel.pin j) :
    flagsAt x n i.val = true ↔ flagsAt x n j.val = true := by
  have k : w.guide.stage.pin i = w.guide.stage.pin j := congrArg Subtype.val e
  have u := w.guide.stage.common i
  rw [k,w.guide.stage.common] at u
  rw [w.flags_iff,w.flags_iff,u]
  simp only [widthAt,k,s]

theorem opening_active (q : w.opening (w.parts.ofAxis i)) :
    w.guide.active (w.guide.stage.pin i) := by
  rw [← w.guide.falls,w.guide.speed,w.guide.stage.common,w.shortening i q,
    w.guide.stage.fixed]
  simp

variable {base : Mem ℕ} (o : w.Conforms base)
include o

theorem priority_rule : w.PriorityRule (flagsAt x n) base (awardAt x n base) := by
  constructor
  · intro i j e f l
    have k : w.afterHubs.ofAxis i = w.afterHubs.ofAxis j := by
      by_cases b : w.opening (w.parts.ofAxis i)
      · exact Subtype.ext (o.last i j b e (w.main_at b f) l)
      exact (w.same_child b e.symm).symm
    exact ⟨mt (w.flags_together e (congrArg Subtype.val k)).mpr f,k⟩
  · intro i j s t h
    rw [w.award_passive _ s,w.award_passive _ t]
    exact h.eq_or_lt.imp_left (fun u => o.inj u)
  intro i a q f t l
  obtain ⟨k,m⟩ := o.pivot _ q (w.main_at q f) a t l
  refine ⟨Subtype.ext k,?_⟩
  rw [w.award_passive _ a,w.award_eq]
  rcases m with h|h
  · rw [ite_eq_left ⟨w.opening_active q,k.symm.trans h⟩]
    exact (o.bound _).trans_le (Nat.le_add_right _ _)
  split <;> omega

end

end Look

end NR53.Front
