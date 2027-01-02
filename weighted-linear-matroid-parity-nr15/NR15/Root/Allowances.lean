import NR15.Root.Shadows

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

variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p J)
    (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
    (p₀ : Index.Presents order 0 J)
    (c₀ : Fabric X D x w v L B line (tonesAt χ price))
    (z₀' : Stack.Lists g₁ (G₀.image e₀))

local notation "tick" => o₀ (e₀ k₀)
local notation "tokens" => Sheet.sequence x w v η L
local notation "ret" => response history o₀ v e₀
local notation "id₀" => chargeId history o₀
local notation "hit" => prizes B history o₀ order J.length



local notation "seats" => chair order o₀ e₀
local notation "awards" => medals B g₁ hit E₀
local notation "darkArms" => Spine.dark χ G₀
local notation "cold" => quota G₀
local notation "deep" => darkQuota χ G₀
local notation "full" => Fintype.card I
local notation "black" => Finset.card (Spine.dark χ univ)

def outsideException (G : Finset I) (e : I → ℕ) (y : Wires.Flagged F) :=
  G.filter fun k => Wires.odd y (e k)

/-- The local circuitry charges before splicing the children. -/
structure Economy (G : Finset I) (χ : I → Bool) (e : I → ℕ) (y : Wires.Flagged F) :
    Prop where
  total : (Wires.complete y.1).1.1 ≤ 2 * Fintype.card I
  restricted : (Wires.restricted y.1).1.1 ≤ 2 * (Spine.dark χ univ).card
  plain : (Wires.plain y).1.1 ≤ 6 * (quota G + 1)
  dense : (Wires.dense y).1.1 ≤ 4 * (darkQuota χ G + 1)
  extra : (outsideException G e y).card ≤ 4 * (quota G + 1)
  dark : (Spine.dark χ (outsideException G e y)).card ≤ 2 * (darkQuota χ G + 1)

theorem blue_card :
    (Spine.dark χ (outsideException G₀ e₀ Z₀)).card =
      ∑ k ∈ G₀, (Wires.odd Z₀ (e₀ k) && decide (χ k = true)).toNat := by
  rw [Spine.dark,outsideException,filter_filter,card_filter]
  exact sum_congr rfl fun i _ => by cases h : Wires.odd Z₀ (e₀ i) <;> cases r : χ i <;> simp

include b₀ d₀ p₀
theorem Booking.limit (β : Bool) : Loom.tax X G₀ x p β ≤ 2*cold + 1 := by
  have := b₀.low d₀ p₀ β
  unfold Loom.tax fund
  split_ifs <;> omega

include c₀
theorem Booking.night : Loom.tax X G₀ x p true ≤ 2*deep + 1 := by
  have := b₀.deep d₀ p₀ c₀
  unfold Loom.tax fund
  split_ifs <;> omega

theorem Booking.count_black : (shadow x).card ≤ black := by
  apply le_trans _ (b₀.dark_seats d₀ p₀ c₀)
  exact card_le_card subset_union_left

include z₀'
theorem Booking.limited (n : L.length ≤ full) :
    (Wires.plain awards).1.1 ≤ 6 * (cold + 1) := by
  have q := b₀.plain d₀ p₀ c₀ z₀' (E₀:=E₀)
  have t := charged_set x.lead seats (b₀.sparse d₀ p₀)
  have y : x.lead.card = (x.lead \ G₀.image seats).card +
      ∑ k ∈ G₀, sourceTax x (order (o₀ (e₀ k))).2 := t
  have := b₀.below d₀ p₀
  have := b₀.limit d₀ p₀ true
  have := b₀.limit d₀ p₀ false
  unfold quota at *
  omega

theorem Booking.compressed :
    (Wires.dense awards).1.1 ≤ 4 * (deep + 1) := by
  have u := b₀.dense d₀ p₀ c₀ z₀' (E₀:=E₀)
  rw [account_eq c₀.ready.issued,reserved_card (b₀.sparse d₀ p₀)] at u
  have := b₀.excess d₀ p₀ c₀
  have := b₀.night d₀ p₀ c₀
  simp only [chair] at *
  omega

end NR15.Root.Loom
