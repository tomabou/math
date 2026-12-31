import NR53.LadderPairCount
import NR53.LadderPairRow
import NR53.LadderDetourCost

/-! Amortize all tests of already granted dormant coordinates, including those created by a simultaneous opening. The right hand side uses only the existing activity budget. -/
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

theorem test_final (hist : w.Passage d β ρ Z V rₐ r_b jₐ N v fₐ b t a) :
    a ≤ 2*(x.1.1.1.1.1.2+1)*(n+1) := by
  refine (Passage.total_pairs w hist).trans (le_trans ?_ w.all_fans)
  exact sum_le_sum fun _ _ => w.across_limit fun _ h => w.tested_side (mem_filter.mp h).2

include g s₀ nextLook whole

theorem test_budget (m : Function.Injective ρ) (hist : w.Passage d β ρ Z V rₐ r_b jₐ
    (n+1) v fₐ (b+t) t' a) :
    a + nextLook.testFund (w.nextOrder nextLook v) ≤ w.testFund ρ + 12*ratePairs n x := by
  have z := sum_le_sum (s:=univ) fun i _ => w.test_row g s₀ nextLook whole m i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← Finset.mul_sum] at z
  have h : a + nextLook.heldCount (w.nextOrder nextLook v) ≤
      w.heldCount ρ + 2*fanWork x.1.1.1.1.1.2 (univ.filter (w.detour nextLook v.L)) :=
    (Nat.add_le_add_right (Passage.total_pairs w hist) _).trans z
  have l := w.fan_detour nextLook v.L
  have r := w.scan_payment g s₀ nextLook whole
  have u₀ : fanWork x.1.1.1.1.1.2 (univ.filter (w.expands nextLook)) + nextLook.coolCost =
      w.coolCost := w.hot_payment nextLook univ
  unfold testFund
  omega

end

/-! Each marked child has at most half of its former group's axes. Full groups never open again. The potential is weighted by the opposite side's size. -/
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

def widthAt (f : Fin n → Fin n) (i : Fin n) :=
  #(univ.filter fun j => f j = f i)

def Halved (Y : Mem Bool) :=
  ∀ i : Fin n, Y i.val = true → w.guide.stage.level i ≠ 2 ∧
    widthAt w.peel.pin i * 2 ≤ widthAt w.guide.stage.pin i

def depthAt (i : Fin n) :=
  if w.guide.stage.level i = 2 then 0 else Nat.log 2 (widthAt w.guide.stage.pin i)

def lightFund := ∑ i : Fin n, w.depthAt i * Reserve.count x.1.1.1.1.1.2 n i.val

omit w in
theorem width_pos (f : Fin n → Fin n) (i : Fin n) : 0 < widthAt f i :=
  card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem child_width (i : Fin n) :
    widthAt w.peel.pin i ≤ widthAt w.guide.stage.pin i := by
  apply card_le_card
  intro j u
  have k : w.parts.ofAxis j = w.parts.ofAxis i :=
    (w.peel.parent j).symm.trans ((congrArg w.parts.ofAxis (mem_filter.mp u).2).trans
      (w.peel.parent i))
  exact mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val k⟩

theorem under_child (i : Fin n) :
    nextLook.depthAt i ≤ Nat.log 2 (widthAt w.peel.pin i) := by
  unfold depthAt
  split
  · exact Nat.zero_le _
  next p =>
    apply Nat.log_mono_right
    apply card_le_card
    intro j u
    have r := (mem_filter.mp u).2
    have t : nextLook.guide.stage.level j ≠ 2 := by
      rwa [← nextLook.guide.stage.common j,r,nextLook.guide.stage.common]
    exact mem_filter.mpr ⟨mem_univ _,(w.cold_child nextLook t).symm.trans
      (r.trans (w.cold_child nextLook p))⟩

theorem light_one (l : w.Halved Y₁) (i : Fin n) :
    (if Y₁ i.val then 1 else 0) + nextLook.depthAt i ≤ w.depthAt i := by
  split
  next b =>
    obtain ⟨h,a⟩ := l i b
    have r := Nat.log_mono_right (b:=2) a
    rw [Nat.log_mul_base (by decide) (width_pos _ _).ne'] at r
    conv_rhs => rw [depthAt,ite_eq_right h]
    rw [add_comm]
    exact (Nat.add_le_add_right (w.under_child nextLook i) _).trans r
  rw [zero_add]
  by_cases t : w.guide.stage.level i = 2
  · simp [depthAt,t,w.grows nextLook _ t]
  conv_rhs => rw [depthAt,ite_eq_right t]
  exact (w.under_child nextLook i).trans (Nat.log_mono_right (w.child_width i))

theorem light_budget (l : w.Halved Y₁) (β : ℕ) :
    lightCost (setup x n β) Y₁ + nextLook.lightFund ≤ w.lightFund := by
  unfold lightFund
  change ∑ i ∈ range n, localCost (setup x n β) Y₁ i + _ ≤ _
  rw [Finset.sum_range,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have y := Nat.mul_le_mul_right (Reserve.count x.1.1.1.1.1.2 n i.val) (w.light_one nextLook l i)
  rw [add_mul,ite_mul,one_mul,zero_mul] at y
  exact y

theorem light_start :
    w.lightFund ≤ logFactor n * (2*(x.1.1.1.1.1.2+1)*(n+1)) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ w.all_fans)
  unfold fanWork lightFund
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply Nat.mul_le_mul_right
  unfold depthAt
  split
  · exact Nat.zero_le _
  have h : widthAt w.guide.stage.pin i ≤ n := by
    unfold widthAt
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  exact Nat.log_mono_right (h.trans (Nat.le_add_right _ 2))

end

/-! Combine the two kinds of additional tests without using additional regularity hypotheses in the last bin. -/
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

def scanFund (ρ : Fin n → ℕ) := w.testFund ρ + w.lightFund
def scanUnits (n C z : ℕ) := C*(100*(z*(logFactor n+1)^2))

omit w in
theorem units_add (n C z y : ℕ) :
    scanUnits n C (z+y) = scanUnits n C z + scanUnits n C y := by
  simp [scanUnits,add_mul,mul_add]

omit w in
theorem units_mono (n C : ℕ) {z y : ℕ} (e : z ≤ y) : scanUnits n C z ≤ scanUnits n C y :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e))

omit w in
theorem volume_units (n C d f s a : ℕ) :
    C*rankVolume n (logFactor n) d f s a ≤ scanUnits n C (n+d+f+1+s+a) := by
  unfold scanUnits rankVolume
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rw [add_mul (n+d+f+1+s),add_mul (n+d+f+1)]
  exact Nat.add_le_add (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (by positivity)) _)
    (Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (logFactor n)]))

theorem start_fund (ρ : Fin n → ℕ) :
    w.scanFund ρ ≤ (6+2*logFactor n)*(x.1.1.1.1.1.2+1)*(n+1) :=
  (Nat.add_le_add (w.testFund_le ρ) w.light_start).trans_eq (by ring)

theorem light_final (Y : Mem Bool) (β : ℕ) :
    lightCost (setup x n β) Y ≤ 2*(x.1.1.1.1.1.2+1)*(n+1) := by
  change (∑ i ∈ range n, localCost (setup x n β) Y i) ≤ _
  rw [Finset.sum_range]
  refine le_trans ?_ w.all_fans
  exact sum_le_sum fun i _ => by
    unfold localCost
    split
    · exact le_rfl
    exact Nat.zero_le _

theorem fan_final (A : Posted F (Fin n)) (β : ℕ) :
    orderedCost (setup x n β) A ≤ 2*(x.1.1.1.1.1.2+1)*(n+1) := by
  rw [w.ordered_trials]
  exact le_trans (sum_le_sum_of_subset (subset_univ _)) w.all_fans

end

/-! Account for the realized program time in a regular or terminal scan. The terminal charge needs no next configuration or rank update. -/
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

include prep current

theorem computed_units (fan : ℕ)
    (l : orderedCost (setup x n (logFactor n)) v.L ≤ fan) :
    cost ≤ scanUnits n C (n+d.1+fan+1+lightCost (setup x n (logFactor n)) Y₁+a) := by
  have r := w.volume_at current.history current.finalState
    (w.scan_stamps prep.ranked prep.times current.exactScan).2 fan l
  exact current.time.trans ((Nat.mul_le_mul_left C r).trans (volume_units ..))

theorem last_bill :
    cost ≤ scanUnits n C (n+1+d.1+6*(x.1.1.1.1.1.2+1)*(n+1)) := by
  have h := w.test_final current.history
  have l := w.light_final Y₁ (logFactor n)
  refine (w.computed_units prep current _ (w.fan_final v.L _)).trans (units_mono _ _ ?_)
  nlinarith

include nextLook

theorem scan_bill (l : w.Halved Y₁) :
    cost + scanUnits n C (nextLook.scanFund (w.nextOrder nextLook v)) ≤
    scanUnits n C (n+1+d.1+15*ratePairs n x+w.scanFund ρ) := by
  have p := w.test_budget prep.ranked prep.times nextLook current.exactScan prep.inj current.history
  have g := w.light_budget nextLook l (logFactor n)
  have r := w.computed_units prep current _
    (w.ranked_fan nextLook current.exactScan (logFactor n) prep.ranked prep.times)
  refine (Nat.add_le_add_right r _).trans ?_
  rw [← units_add]
  apply units_mono
  unfold scanFund
  omega

end

end Look

end NR53.Front
