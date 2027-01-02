import NR15.Root.StockMarkerPay
import NR15.Root.VaultCook

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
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

def lot (v : View F) (y : Answer) := picked (roster v y) (pigment v)

theorem quick_lot : Quick F (fun x : View F × Answer => 2*total x.1)
    (fun x => lot x.1 x.2) := by
  have t : Quick F (fun x : View F × Answer => 2*total x.1)
      (fun x => (roster x.1 x.2,pigment x.1)) :=
    quick_roster.pair (quick_pigment.compose Fixed.left)
  apply t.after (show Quick F (fun x : Stack × Mem Bool => x.1.1)
      (fun x => picked x.1 x.2) from
    Stack.paid_take _ Fixed.left
      (show Fixed F (fun x : (Stack × Mem Bool) × ℕ => x.1.2 x.2) by circuit)
      (Quick.unit _) (fun _ => le_add_of_nonneg_right zero_le_one))
  intro x
  exact Stack.take_len _ _ _

def clearGrid (v : View F) (D : Factors F) (y : Answer) :=
  dumped (total v) D (lot v y) (roster v y)

abbrev FlushArg (F : Type) := (View F × Answer) × (ℕ × Bool) × Factors F

def flushPrep (x : FlushArg F) : Push F :=
  ((total x.1.1,x.2.1.2),x.2.1.1,x.2.2,lot x.1.1 x.1.2,roster x.1.1 x.1.2)

theorem quick_flush : Quick F (fun x : FlushArg F => 2*total x.1.1) flushPrep :=
  Quick.pair (Quick.fixed _ (by circuit)) (Quick.pair (Quick.fixed _ (by circuit))
    (Quick.pair (Quick.fixed _ (by circuit)) ((quick_lot.compose Fixed.left).pair
      (quick_roster.compose Fixed.left))))

def clearJob (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) : Job F (FlushArg F) (Factors F) :=
  (Job.fast _ _ quick_flush).seq (Vault.unpack F u)

def clearFee (v : View F) (R G : ℕ) (flag : Bool) (y : Answer) (D : Factors F) (ε : ℝ) :=
  toll ε (total v) R G (lot v y).1 (Port.width D) (roster v y).1 flag

theorem clear_runs (u : 0 < ε) (p : (lot v y₀).1 ≤ (roster v y₀).1)
    (h : flag = true → Crossed R₀ G₀ (Port.width D₀) ∧ (lot v y₀).1+1 ≤ R₀)
    (b : clearFee v R₀ G₀ flag y₀ D₀ ε ≤ n) :
    (clearJob F u).Runs ((v,y₀),(R₀,flag),D₀) (clearGrid v D₀ y₀) n := by
  refine ⟨_,⟨rfl,?_⟩,unpack_runs u p h b⟩
  change 2*total v+1 ≤ n
  unfold clearFee Vault.toll at b
  omega

end NR15.Root.Board
