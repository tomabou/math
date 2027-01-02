import NR15.Tier.XcPush
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}



theorem name_push (h : Pile F) (p q t i : ℕ) (b : F) (x : Data F)
    (r : k ≤ h.2.1) :
    savedName (Pile.add h t p b x i) q k = savedName h p k := by
  have e : k ≠ h.2.1+1 := by omega
  unfold savedName
  have t₁ : k ≠ (Pile.add h t p b x i).2.1 := e
  refine (ite_eq_right t₁).trans ?_
  simp only [Pile.add,store]
  split <;> rfl

theorem pointer_frozen (p : k ≤ level y o i) :
    pointer y (o+1) i k = pointer y o i k := by
  by_cases x : i ∈ area n y.tape o
  · rw [pointer,(added x).1]
    exact name_push _ _ _ _ _ _ _ p
  rw [pointer,idle x,Refill.skipped (x:=y) x]
  rfl

theorem pointer_grows (p : i ∈ area n y.tape o) :
    pointer y (o+1) i (level y (o+1) i) = (y.flags o).1 := by
  simp only [pointer,savedName,level,ite_true,(added p).2]

theorem pointer_at (p : i ∈ area n y.tape o) (e : o < m) :
    pointer y m i (level y (o+1) i) = (y.flags o).1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|b
    · exact pointer_grows p
    rw [pointer_frozen (level_mono y i b),ih b]

theorem charge_eq (e : o < y.count) (p : (y.flags o).1 = (Old.pin n y.tape o).val) :
    charge y o i = (R).col o i := by
  have u : (orderTag n y.tape).col o i = y.vectors o i.val :=
    rectangle_in y.vectors e i.isLt
  change charge y o i = offset (Old.pin n y.tape o) ((orderTag n y.tape).col o) i
  by_cases g : i = Old.pin n y.tape o
  · subst i; simp [charge,offset,u,p,axis]
  simp [charge,offset,u,p,axis,Fin.val_inj,g,Ne.symm g]

end NR15.Radius
