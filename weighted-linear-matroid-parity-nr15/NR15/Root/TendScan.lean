import NR15.Root.TendPalette
import NR15.Root.LedgerM1

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

abbrev Brief (F : Type) := Cargo.Desk F × (Mem ℕ × Mem Bool) × Cards F × Grid F
def more (v : Brief F) (j : ℕ) : Parcel :=
  ((v.2.1.1,v.2.1.2,v.1.2.2.1),blockAt v.2.2.1 j)
abbrev Sample (F : Type) := Cargo.Desk F × Grid F × ℕ × Stack
def test (F : Type) [Field F] [DecidableEq F] (δ : 0 < ε) : Job F (Sample F) Stack :=
  ((Vault.prepare F δ).along (fun x => draft x.1 x.2.2.2) (by circuit)).seq <|
    ((Job.fast _ _ Ledger.quick_inspect).along (fun x => x.1.2) (by circuit)).seq <|
    (Job.step (fun x => (x.1.2,x.2)) (by circuit)).seq <|
    (Partition.job M1.pay_process).seq (Job.step Prod.snd (by circuit))
def scan (F : Type) [Field F] [DecidableEq F] (δ : 0 < ε) : Job F (Brief F × ℕ) Stack :=
  ((Job.fast _ _ quick_gather).along (fun x => more x.1 x.2) (by circuit)).seq <|
    (Job.step (fun x => (x.1.1.1,x.1.1.2.2.2,x.1.2,x.2)) (by circuit)).seq <|
      Job.toggle (fun x => decide (0 < x.2.2.2.1)) (by circuit) (test F δ)
        (Job.step (fun _ => Stack.zero) (by circuit))

theorem cost (c : Cargo.Capped ε X₀ r₀ desk χ Q) :
    2*(Q.card+1)*((Spine.dark χ Q).card+1) ≤ bid desk.1.2 X₀ χ Q := by
  have l := Nat.mul_le_mul (show Q.card+1 ≤ 2*Q.card by have := c.pos;omega)
    ((Nat.succ_le_succ c.small).trans c.cheap.1)
  have d := Nat.le_mul_of_pos_left (X₀*Q.card) (scale_one desk.1.2)
  rw [mul_assoc 2 (Q.card+1)]
  apply le_trans _ c.bound
  rw [mul_comm _ X₀,mul_left_comm X₀ 2] at l
  simp only [Nat.succ_eq_add_one] at l
  omega

end NR15.Root.Tend
