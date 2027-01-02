import NR15.Root.Damper
import NR15.Root.Trip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

variable {W₀ : Stages I F} {h₀ : Finset ℕ}
    {X₀ : List (Net.Token I F)} {Z₂ : Net.Deck I F}
    {u₂ : ℕ → ℕ}


variable {ids : DNS.Stack} {W₁ : DNS.Book} {E₁ : Mem DNS.Stack}

variable {pre : Leads F}

local notation "tokens" => Sheet.sequence x w v η L
local notation "pack₀" => dropoff B history order J.length g₁ o₀ r₁ L₀ pre E₁
local notation "nfull" => Fintype.card I
local notation "deep" => darkQuota χ G₀
local notation "nblack" => Spine.dark χ univ

open NR15.Root.Index (Schema Itinerary)
variable {σ τ : Schema}


variable {s₂ : I → ℕ}
    {c₁ c₂ : ℕ} {A₁' : Index.Archive F}
local notation "seats" => chair order o₀ e₀

open NR15.Root.Index (allowance rate charge)
def seatCost (h : ℕ) (σ : Schema) (p d : ℕ) :=
  44 * rate h σ * p + Index.full h σ * (2*d)

def boarding (h : ℕ) (σ : Schema) (p d j : ℕ) :=
  seatCost h σ p d + 2*rate h σ*j

def travelCost (h n c : ℕ) (σ τ : Schema) (p d q r j k : ℕ) :=
  3+n + Index.charge h c + boarding h σ p d j + boarding h τ q r k

theorem travel_bound
    (b : l + allowance h σ y c₁ + allowance h τ w c₂ ≤
      3 + n + allowance h σ x c + 2 * rate h σ * j +
        allowance h τ y c₁ + 2 * rate h τ * k)
    (a : x.potential ≤ y.potential+p)
    (d : (shadow x).card ≤ (shadow y).card+q)
    (z : y.potential ≤ m) (o : (shadow y).card ≤ r) :
    l ≤ travelCost h n c σ τ p q m r j k := by
  have y₁ := Nat.mul_le_mul_left (44*rate h σ) a
  have y₂ := Nat.mul_le_mul_left (Index.full h σ) (Nat.mul_le_mul_left 2 d)
  have z₁ := Nat.mul_le_mul_left (44*rate h τ) z
  have z₂ := Nat.mul_le_mul_left (Index.full h τ) (Nat.mul_le_mul_left 2 o)
  rw [Nat.mul_add] at y₁
  rw [Nat.mul_add,Nat.mul_add] at y₂
  simp only [allowance,← shadow_eq] at b
  unfold travelCost boarding seatCost
  omega


end NR15.Root.Loom
