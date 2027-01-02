import NR15.Tier.XcAge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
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

def level (y : Refill.File F) (o : ℕ) (i : Fin n) := (y.pile n o i).2.1

def charge (y : Refill.File F) (o : ℕ) (i : Fin n) :=
  y.vectors o i.val - if decide (i.val = (y.flags o).1) then 1 else 0

def pointer (y : Refill.File F) (o : ℕ) (i : Fin n) (k : ℕ) :=
  savedName (y.pile n o i) (y.cell i.val o).1 k

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n

theorem added (x : i ∈ area n y.tape o) :
    y.pile n (o+1) i = Pile.add (y.pile n o i) ((y.flags o).2.2.2.1.toNat)
       (y.cell i.val o).1 (charge y o i) (y.data o) i.val ∧
    (y.cell i.val (o+1)).1 = (y.flags o).1 := by
  change (y.flags o).2.2.2.2 i.val = true at x
  change (y.write i.val o (y.cell i.val o)).2.2 = _ ∧ (y.write i.val o (y.cell i.val o)).1 = _
  simp only [Refill.File.write,x,ite_true,charge,Refill.File.pile,Refill.File.cell,and_self]

theorem idle (x : i ∉ area n y.tape o) :
    y.pile n (o+1) i = y.pile n o i :=
  congrArg (fun x => x.2.2) (Refill.skipped (x:=y) x)

theorem level_add (x : i ∈ area n y.tape o) :
    level y (o+1) i = level y o i + 1 := by
  rw [level,(added x).1];rfl

theorem level_idle (x : i ∉ area n y.tape o) :
    level y (o+1) i = level y o i := by
  rw [level,idle x];rfl

theorem level_mono (y : Refill.File F) (i : Fin n) : Monotone (fun k => level y k i) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases x : i ∈ area n y.tape k
  · rw [level_add x];omega
  rw [level_idle x]

theorem level_exists (e : 0 < k) (u : k ≤ level y m i) :
    ∃ o < m, i ∈ area n y.tape o ∧ level y (o+1) i = k := by
  induction m with
  | zero => exact absurd u (Nat.not_le.mpr e)
  | succ m ih =>
    by_cases b : k ≤ level y m i
    · obtain ⟨o,d,r⟩ := ih b
      exact ⟨o,Nat.lt_succ_of_lt d,r⟩
    by_cases x : i ∈ area n y.tape m
    · rw [level_add x] at u
      exact ⟨m,Nat.lt_succ_self _,x,by rw [level_add x];omega⟩
    rw [level_idle x] at u
    exact absurd u b

theorem tall_size : ((Repair.length (y.pile n m i)):ℤ) = (R).tall m i := by
  induction m with
  | zero => simp [Route.tall];rfl
  | succ m ih =>
    rw [Route.tall_next]
    split
    next x =>
      rw [(added x).1,length_add,Nat.cast_add,ih,add_comm]
      rfl
    next x => rwa [idle x,add_zero]

end NR15.Radius
