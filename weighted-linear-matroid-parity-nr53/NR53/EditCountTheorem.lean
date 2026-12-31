import NR53.EditCountTotal
import NR53.EditCountLists

/-! The sparse board cost over an arbitrary subset of the actual stops. The linear factor uses only the total support size and number of stops. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
variable {L : Finset ℕ} {s t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online Held.Online.Sweep Held.Online.Flex
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}
open Alarm.Pilot (fetch message)
open Windows.Pending (span)
variable {Y : Type} {y : I → Y} {T : I → ℝ} {m n w : ℕ} {o b : Bool}
variable {N M D : I → ℕ} {P U : I → Mem ℕ} {E : I → Series} {p u : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}
  {l : Series} {H : I → Series}
open Skew Skew.Hubs Front Front.Look Bands
open Alarm hiding range
variable {π : Relay.Scan F} {c : ℕ} {γ : Device F}
open Classical
variable {W : Finset ℕ} {K : Mem ℕ}

def editRate (a : Track F) (δ : ℝ) (π : Relay.Scan F) (γ : Device F) (j : ℕ) :=
  a.sliceRate δ (a.pos j) (a.wide+1) (a.top+1) (a.editSize π γ j) +
  a.sliceRate δ (a.middle j) (a.wide+1) (a.top+1) (a.editSize π γ j)

def editUnits (a : Track F) :=
  12*SparseKeys.depth (a.top+1+(a.wide+1))*(a.editCap+Cruise.durationLimit a)

def editBill (a : Track F) (δ : ℝ) (t : ℕ) :=
  2*((a.editUnits:ℝ)+meterFee δ a.high a.cols a.window t)

theorem rate_inc (h : j ≤ k) :
    a.sliceRate δ s n m j ≤ a.sliceRate δ s n m k :=
  add_le_add_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))) _

theorem billed_edits (v : Selected J a) (h : 0 ≤ δ) (u : a.high ≤ t) (g : a.Sparse t)
    (r : Relay.Performs π c) (b : L ⊆ range a.stops) (γ : Device F) :
    (∑ i ∈ L, a.editRate δ π γ i) + 2*terminal δ (fetch F) a.history 1 ≤ a.editBill δ t := by
  have f := edit_total v.toFull.recorded r γ
  have k : (∑ i ∈ L, (a.editSize π γ i + 1)) ≤ a.editCap + Cruise.durationLimit a := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg b (fun _ _ _ => Nat.zero_le _))
    rw [sum_add_distrib]
    exact Nat.add_le_add f (by simpa using Cruise.test_tally v.toSound r)
  simp only [editRate,sum_add_distrib]
  exact (full_rates v h u g b (a.editSize π γ)).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ k)) _) (by norm_num))

/-! Numerical bound for all edits. The initial number of positive records enters additively, even if a very long history has been loaded. -/
section

def boardVolume (a : Track F) := (a.window+a.high/a.window+1)*(a.high*a.cols)
def boardUnits (a : Track F) :=
  SparseKeys.depth (a.top+1+(a.wide+1))*(a.boardVolume+Cruise.initialMass a)

omit [Field F] [DecidableEq F] in
theorem board_large (a : Track F) : a.high*a.cols ≤ a.boardVolume :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

omit [Field F] [DecidableEq F] in
theorem board_more (a : Track F) : a.boardVolume ≤ a.boardUnits :=
  (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem physical_ink (v : a.Sound) (h : a.Sparse (16*a.high)) :
    inkCount a.wide a.start ≤ 16*(a.high*a.cols) := by
  apply (sum_le_sum (s:=univ) (fun i _ => h i)).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm,← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_of_succ_le v.fit.cols)

theorem edits_linear (v : a.Sound) (h : a.Sparse (16*a.high)) :
    a.editCap+Cruise.durationLimit a ≤ 24*(a.boardVolume+Cruise.initialMass a) := by
  have q := physical_ink v h
  have z := (Nat.mul_le_mul v.fit.rows v.fit.cols).trans a.board_large
  have m := board_large a
  unfold editCap Cruise.durationLimit
  linarith only [q,z,m,Nat.zero_le a.top,Nat.zero_le (a.top*a.wide),Nat.zero_le a.wide,Nat.zero_le (Cruise.initialMass a),
    Nat.zero_le a.boardVolume]

theorem units_linear (v : a.Sound) (h : a.Sparse (16*a.high)) :
    a.editUnits ≤ 288*a.boardUnits := by
  exact (Nat.mul_le_mul_left _ (edits_linear v h)).trans_eq (by unfold boardUnits;ring)

theorem portions_sixteen (h : 0 < s) :
    portions m s (16*m) ≤ 16*(s+m/s+1) := by
  have y : m ≤ (m/s+1)*s := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ m h).le
  have t := Nat.div_le_div_right (Nat.mul_le_mul_left 16 y) (c:=s)
  rw [← Nat.mul_assoc,Nat.mul_div_cancel _ h] at t
  exact (min_le_left ..).trans (by omega)

theorem volume_linear (v : a.Sound) :
    meterVolume a.high a.cols a.window (16*a.high) ≤ 16*a.boardUnits :=
  (Nat.mul_le_mul_right _ (portions_sixteen v.fit.live)).trans
    ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (board_more a)))

end

/-! The sparse matrix program and the final board price together cost one logarithmic factor times the scalar matrix volume and the initial record count. -/
def boardCost (a : Track F) (δ : ℝ) :=
  Windows.Pending.scale δ a.window * (a.boardUnits:ℝ)

theorem board_bound (v : a.Sound) (h : a.Sparse (16*a.high)) (d : 0 ≤ δ) :
    a.editBill δ (16*a.high) ≤ 6336*a.boardCost δ := by
  have q := Windows.Pending.one_scale d v.fit.live
  have y : (a.editUnits:ℝ) ≤ 288*(a.boardUnits:ℝ) := by exact_mod_cast units_linear v h
  have w : (meterVolume a.high a.cols a.window (16*a.high):ℝ) ≤ 16*(a.boardUnits:ℝ) := by
    exact_mod_cast volume_linear v
  have t := mul_le_mul_of_nonneg_left w (zero_le_one.trans q)
  have m := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) a.boardUnits) q
  unfold editBill meterFee boardCost
  linarith only [y,t,m]

theorem total_edit_rate (v : Selected J a) (h : a.Sparse (16*a.high))
    (r : Relay.Performs π c) (d : 0 ≤ δ) (γ : Device F) :
    (∑ i ∈ range a.stops, a.editRate δ π γ i) ≤ 6336*a.boardCost δ := by
  have l := (billed_edits v d (by omega) h r (Subset.refl _) γ).trans (board_bound v.toSound h d)
  have t : 0 ≤ terminal δ (fetch F) a.history 1 := by
    unfold terminal Windows.Pending.expense Windows.Pending.scale
    positivity
  linarith only [t,l]

/-! The first program returns a board usable by the alarm scan. The second program is called only after the decisions of that scan. They accept the scalar edit lists of the respective phases. -/
section

def approach (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  a.beforeEdits π γ i (addresses (a.labelsIn π γ i)) (addresses (a.coeffIn π γ i))

def retreat (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  a.afterEdits π γ i (addresses (a.labelsOut π γ i)) (addresses (a.coeffOut π γ i))

variable (r : 0 < δ) (v : ∀ i, Recorded J (A i)) (b₀ : Relay.Performs π c)
  (j₁ : ∀ i, S i < (A i).stops) (γ : Device F)
include r v b₀ j₁

theorem approach_program :
    Paid F (fun i => (A i).boardArgs (S i) ((A i).beforeBoard (S i))
      ((A i).approach π γ (S i)))
      (fun i => (A i).midBoard π γ (S i))
      (fun i => (A i).editRate δ π γ (S i)) := by
  have q := paid_before_board r v b₀ j₁ (fun i => exact_arrival (γ:=γ) (v i) b₀ (j₁ i))
  apply q.mono
  intro i
  apply le_trans _ (le_add_of_nonneg_right (zero_le_one.trans slice_one))
  apply rate_inc
  simp only [addresses,editSize]
  omega

theorem retreat_program :
    Paid F (fun i => (A i).boardArgs (S i) ((A i).midBoard π γ (S i))
      ((A i).retreat π γ (S i)))
      (fun i => (A i).beforeBoard (S i+1))
      (fun i => (A i).editRate δ π γ (S i)) := by
  have q := paid_after_board r v b₀ j₁ (fun i => exact_departure (γ:=γ) (v i) b₀ (j₁ i))
  apply q.mono
  intro i
  apply le_trans _ (le_add_of_nonneg_left (zero_le_one.trans slice_one))
  apply rate_inc
  simp only [addresses,editSize]
  omega

end

/-! Two uniform deterministic programs for the matrix part of a movement, given the edit lists at the corresponding times. The very same runs produce the intermediate boards and the aggregate time. -/
abbrev BoardState (F : Type) := Ledger × Desk F
abbrev BoardInput (F : Type) := (((ℕ × ℕ) × ℕ) × ℕ × BoardState F) × Edits F
abbrev BoardCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (BoardInput F) (BoardState F)

def inputA (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) : BoardInput F :=
  a.boardArgs i (a.beforeBoard i) (a.approach π γ i)

def inputB (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) : BoardInput F :=
  a.boardArgs i (a.midBoard π γ i) (a.retreat π γ i)

def replayTime (a : Track F) (π : Relay.Scan F) (γ : Device F) (x y : BoardCode F) :=
  ∑ i ∈ range a.stops, ((x.run (a.inputA π γ i)).2 + (y.run (a.inputB π γ i)).2)

theorem board_programs (J : Issuer F) (γ : Device F) (r : Relay.Performs π c) (d : 0 < δ) :
    ∃ (x y : BoardCode F) (C : ℕ), ∀ a : Track F, Selected J a → a.Sparse (16*a.high) →
      (∀ i < a.stops, (x.run (a.inputA π γ i)).1 = a.midBoard π γ i ∧
        (y.run (a.inputB π γ i)).1 = a.beforeBoard (i+1)) ∧
      (a.replayTime π γ x y:ℝ) ≤ C * a.boardCost δ := by
  let K := Σ a : {a : Track F // Recorded J a}, Fin a.val.stops
  let A := fun i : K => i.1.val
  let S := fun i : K => i.2.val
  have v (i : K) : Recorded J (A i) := i.1.property
  have w (i : K) : S i < (A i).stops := i.2.isLt
  obtain ⟨x,P,f⟩ := approach_program d v r w γ
  obtain ⟨y,Q,g⟩ := retreat_program d v r w γ
  refine ⟨x,y,(P+Q)*6336,?_⟩
  intro a h b
  let tick := fun i (l : i < a.stops) => (⟨⟨a,h.toFull.recorded⟩,⟨i,l⟩⟩ : K)
  refine ⟨fun i l => ⟨(f (tick i l)).1,(g (tick i l)).1⟩,?_⟩
  have s := mul_le_mul_of_nonneg_left (total_edit_rate h b r d.le γ)
    (Nat.cast_nonneg (α:=ℝ) (P+Q))
  rw [← mul_assoc] at s
  rw [replayTime,Nat.cast_sum,Nat.cast_mul]
  push_cast at s ⊢
  apply le_trans _ s
  rw [mul_sum]
  refine sum_le_sum fun i l => ?_
  rw [add_mul]
  exact add_le_add (f (tick i (mem_range.mp l))).2 (g (tick i (mem_range.mp l))).2

end NR53.Phys.Uncut.Timeline.Track
