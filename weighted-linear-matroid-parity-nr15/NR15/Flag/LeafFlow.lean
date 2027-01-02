import NR15.Flag.LeafLaneRule
import NR15.Flag.LeafClock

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
variable {prog : Code F (RankInput F) (Cursor F)} {cost : ℕ}
  (current : w.Computed prog C d ρ Z rₐ r_b Y₁ r_d Sₐ V u v fₐ b t t' a cost)


/-! After the last release of a branch there is no remaining charge.
If there is a released child with an empty pile, transfer all its axes
now and give up the credit at its former center. -/
def coins (i : Fin n) :=
  if w.debt (w.guide.stage.pin i) = 0 then 0 else w.depthAt i

def wallet := ∑ i : Fin n, w.coins i * Reserve.count x.1.1.1.1.1.2 n i.val

theorem coins_le (i : Fin n) : w.coins i ≤ w.depthAt i := by
  unfold coins
  split <;> omega

theorem wallet_bound : w.wallet ≤ w.lightFund :=
  sum_le_sum fun i _ => Nat.mul_le_mul_right _ (w.coins_le i)

theorem closed_good (l : ¬ w.opening (w.parts.ofAxis i)) :
    flagsAt x n i.val ≠ true := by
  intro y
  have e : widthAt w.guide.stage.pin i = widthAt w.peel.pin i := by
    rw [← w.group_count,← w.split_count,(w.hold_part l).1]
  have z := ((w.flags_iff _).mp y).2
  have d := width_pos w.peel.pin i
  omega

theorem spend_full (i : Fin n) :
    (if fullFlagsAt x n i.val then 1 else 0) + nextLook.coins i ≤ w.coins i := by
  have positive := (w.drops nextLook (w.guide.stage.pin i))
  have active : w.opening (w.parts.ofAxis i) → w.debt (w.guide.stage.pin i) ≠ 0 := by
    intro a
    exact (Nat.zero_le _).trans_lt (positive.2 (by
      rw [show w.parts.ofAxis (w.guide.stage.pin i) = w.parts.ofAxis i from
        Subtype.ext (w.guide.stage.fixed i)]
      exact a)) |>.ne'
  have l := w.light_one nextLook w.flags_halved i
  by_cases cold : w.debt (w.guide.stage.pin i) = 0
  · have shut : ¬ w.opening (w.parts.ofAxis i) := fun e => active e cold
    have code : fullFlagsAt x n i.val ≠ true := by
      rw [ne_eq,w.full_flags]
      exact fun y => y.elim (w.closed_good shut) (fun a => shut a.1)
    rw [ite_eq_right code,zero_add,coins,coins,ite_eq_left cold]
    by_cases a : nextLook.guide.stage.level i = 2
    · simp [depthAt,a]
    rw [(w.next_group nextLook a).2,(w.hold_part shut).2,
      ite_eq_left (Nat.eq_zero_of_le_zero (positive.1.trans_eq cold))]
  conv_rhs => rw [coins,ite_eq_right cold]
  by_cases a : fullFlagsAt x n i.val = true
  · rw [ite_eq_left a]
    rcases (w.full_flags _).mp a with b|⟨open₁,many,one⟩
    · rw [ite_eq_left b] at l
      exact (Nat.add_le_add_left (nextLook.coins_le i) _).trans l
    have gone : nextLook.coins i = 0 := by
      by_cases e : nextLook.guide.stage.level i = 2
      · simp [coins,depthAt,e]
      rw [coins,(w.next_group nextLook e).2]
      have f : nextLook.debt (w.peel.pin i) = 0 := by
        have e₀ := w.unseal_head open₁
        rw [w.unseal_part open₁] at e₀
        rw [debt,(w.unseal_data open₁ (w.within_group e₀)).2.2]
        simp [lower,Pile.pop,one]
      rw [ite_eq_left f]
    rw [gone,add_zero,depthAt,ite_eq_right (by rw [w.shortening _ open₁]; decide)]
    exact Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  rw [ite_eq_right a,zero_add]
  exact (nextLook.coins_le i).trans (le_trans (Nat.le_add_left ..) l)

theorem full_budget (β : ℕ) :
    lightCost (setup x n β) (fullFlagsAt x n) + nextLook.wallet ≤ w.wallet := by
  unfold wallet
  change ∑ i ∈ range n, localCost (setup x n β) (fullFlagsAt x n) i + _ ≤ _
  rw [Finset.sum_range,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have y := Nat.mul_le_mul_right (Reserve.count x.1.1.1.1.1.2 n i.val) (w.spend_full nextLook i)
  rw [add_mul,ite_mul,one_mul,zero_mul] at y
  exact y


def spending (ρ : Fin n → ℕ) := w.testFund ρ + w.wallet

include prep current nextLook in
theorem full_bill (l : Y₁ = fullFlagsAt x n) :
    cost + scanUnits n C (nextLook.spending (w.nextOrder nextLook v)) ≤
    scanUnits n C (n+1+d.1+15*ratePairs n x+w.spending ρ) := by
  have p := w.test_budget prep.ranked prep.times nextLook current.exactScan prep.inj current.history
  subst Y₁
  have g := w.full_budget nextLook (logFactor n)
  have r := w.computed_units prep current _
    (w.ranked_fan nextLook current.exactScan (logFactor n) prep.ranked prep.times)
  refine (Nat.add_le_add_right r _).trans ?_
  rw [← units_add]
  apply units_mono
  unfold spending
  omega

def CheckedCost (prog : Code F (RankInput F) (Cursor F)) (C : ℕ) (ρ : Fin n → ℕ)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (d : Alarm.Record) (cost : ℕ) : Prop :=
  ∃ Z r p base Y old S V u f b k t a, w.PreparedAt ρ Z r p base Y old S ∧
    Y = fullFlagsAt x n ∧ w.Computed prog C d ρ Z r p Y old S V u v f b k t a cost

def CheckedVisits {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P)
    (prog : Code F (RankInput F) (Cursor F)) (C : ℕ)
    (ρ : Fin n → ℕ) (ds : List Alarm.Record) (cost : ℕ) : Prop :=
  match ds with
  | [] => cost = 0
  | d :: l => ∃ v c t, w.CheckedCost prog C ρ v d c ∧ cost = c+t ∧
      (l = [] ∧ t = 0 ∨ ∃ y : Look w.peel.hubs (hopBack x) w.peel.parts,
        CheckedVisits y prog C (w.nextOrder y v) l t)
termination_by ds.length


theorem checked_budget_full {ds : List Alarm.Record} (s : w.CheckedVisits prog C ρ ds cost) :
    cost ≤ scanUnits n C (ds.length*(n+1)+(ds.map Prod.fst).sum+15*bankPairs n x ds.length +
      6*(x.1.1.1.1.1.2+1)*(n+1)+w.spending ρ) := by
  induction ds generalizing U H D R x P ρ cost with
  | nil =>
    rw [CheckedVisits] at s
    rw [s]
    exact Nat.zero_le _
  | cons d l ih =>
    rw [CheckedVisits] at s
    obtain ⟨v,c,t,⟨Z,r,p,base,Y,old,S,V,u,f,b,k,t',a,j,m,q⟩,rfl,h⟩ := s
    simp only [List.length_cons,List.map_cons,List.sum_cons,add_mul,one_mul]
    rcases h with ⟨rfl,rfl⟩|⟨y,h⟩
    · exact (w.last_bill j q).trans (units_mono _ _ (by simp; omega))
    have g := w.full_bill j y q m
    have r := ih y h
    have z : (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 := rfl
    rw [z] at r
    rw [bankPairs_step w.positive y.positive]
    exact visit_arith g r


theorem checked_total (o : Branched.Rescan.Period.Layered n x) {ds : List Alarm.Record}
    (s : w.CheckedVisits prog C ρ ds cost) :
    cost ≤ scanUnits n C (ds.length*(n+1)+(ds.map Prod.fst).sum+
      (582+2*logFactor n)*(x.1.1.1.1.1.2+1)*(n+1)) := by
  have r := w.state.quota_layer o ds.length
  have u := (Nat.add_le_add_left w.wallet_bound (w.testFund ρ)).trans (w.start_fund ρ)
  refine (w.checked_budget_full s).trans (units_mono _ _ ?_)
  unfold spending
  nlinarith

end Look
end NR53.Front

