import NR15.Root.PhaseDifferences

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

variable {W₀ : Finset I} {P : Pair F} {y₂ : Answer} {G R k l' : ℕ}

open NR15.Root.Mileage (Scale)
variable {V : Finset I} {N K₀ : ℕ} {H : Finset J}

open Real
variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

theorem Step.temp (R G : ℕ) :
    Port.width (selected (plea R G v P y₁)) =
     Mileage.temp R G (Port.width P.1.2) (via v P.1.1 y₁).1 (via v P.2.1 y₁).1 := by
  rw [Mileage.temp]
  split
  next p => exact s₀.value_light p
  next p => exact value_late (not_lt.mp p)

theorem Step.fee_eq (R G : ℕ) (ε : ℝ) :
    charge ε (plea R G v P y₁) =
      Mileage.costs R G (total v) (via v P.1.1 y₁).1 (Port.width P.1.2) (via v P.2.1 y₁).1
        (lot v y₁).1 (roster v y₁).1 ε := by
  simp only [charge,Mileage.costs,Mileage.buildFee,Mileage.resetFee,fee,actual,since,
    cookArg,clearFee,redo,inputCheck,control,plea,compress,decide_eq_true_eq,s₀.zero]
  rw [← s₀.temp R G]
  by_cases k : G^5 < R <;> simp [k,plea]
  all_goals rfl

theorem Step.meter (e : Scale N R G ε) (o₀ : 2*total v+1 ≤ N)
    (r : Limit R G v) (u : Sound M W U U₀ o a c rank γ id v R G P) :
    Mileage.Sizes N R G (total v) (via v P.1.1 y₁).1 (Port.width P.1.2) (via v P.2.1 y₁).1
        (lot v y₁).1 (roster v y₁).1 := by
  have b := s₀.post.limit
  have f := r.rows
  exact ⟨o₀,by omega,s₀.post.room,s₀.hasActual.1,s₀.hasSince.1,
    (gap_width s₀.cur.toRecord s₀.post s₀.sub s₀.rise).trans (by omega),
    (gap_width s₀.base.toRecord s₀.post s₀.prevs s₀.rising).trans (by omega),u.bound⟩

theorem Step.quota (r : Limit R G v) (u : Sound M W U U₀ o a c rank γ id v R G P)
    (x : tight R G v P) (cap : y₁.1 ≤ G)
    (k : G^8 < R → (changes o b).card*2 + y₁.1*2 ≤ K₀)
    (y : R ≤ G^8 → G^5 < R → rankBase R H) :
    Mileage.Charge R G K₀ (via v P.1.1 y₁).1 (Port.width P.1.2)
      (via v P.2.1 y₁).1 (thin H a b) (thin H c a) := by
  refine ⟨?_,fun h j => s₀.dimension r cap (y h j) x h j⟩
  intro h
  have z := (Nat.pow_le_pow_right r.cap (by decide : 5 ≤ 8)).trans_lt h
  exact ⟨(u.capBase z).trans s₀.growing,s₀.widen,s₀.final_size.trans (k h)⟩

theorem Step.debit (R G : ℕ) (H : Finset J) :
    let x := plea R G v P y₁
    Mileage.Post R G (Port.width P.1.2) (via v P.1.1 y₁).1 (via v P.2.1 y₁).1
      (thin H c a) (thin H a b) (Port.width (outcome x).2.2.1.2)
      (if resetHere (inputCheck x) then 0 else thin H c b) := by
  intro x
  refine ⟨?_,?_,?_⟩
  · rw [← s₀.temp R G]; exact current_width (x:=x)
  · split
    · exact Nat.zero_le _
    exact thin_triangle _ _ _ _
  rw [← s₀.temp R G]
  intro q
  exact ite_eq_left q

end NR15.Root.Board.Phase
