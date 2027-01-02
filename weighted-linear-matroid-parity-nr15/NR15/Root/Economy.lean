import NR15.Root.Allowances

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


include b₀ d₀ p₀ c₀

theorem Booking.extras :
    (outsideException G₀ e₀ awards).card ≤ 4 * (cold + 1) := by
  have t := exceptional G₀ e₀ hit χ
  have y := (b₀.exceptions d₀ p₀ c₀ true).trans (b₀.limit d₀ p₀ true)
  have z := (b₀.exceptions d₀ p₀ c₀ false).trans (b₀.limit d₀ p₀ false)
  exact t.trans_le (by omega)

theorem Booking.total (a : Course X D x J w L) :
    (Wires.complete (publish B)).1.1 ≤ 2 * Fintype.card I ∧
    (Wires.restricted (publish B)).1.1 ≤ 2 * (Spine.dark χ univ).card := by
  obtain ⟨y,u,r,_⟩ := a.script.trace.cost
  have h := b₀.venue.cap
  have q : x.lead.card ≤ x.potential := Nat.le_add_right _ _
  have g : Index.fees w ≤ w.account := Nat.le_add_left _ _
  rw [account_eq c₀.ready.issued] at r
  have t := b₀.count_black d₀ p₀ c₀
  exact ⟨c₀.full_size.trans (by omega),c₀.black_size.trans (by omega)⟩

include z₀'
theorem Booking.economy (a : Course X D x J w L) :
    Economy G₀ χ e₀ awards := by
  obtain ⟨l,r⟩ := b₀.total d₀ p₀ c₀ a
  have n := (Nat.le_add_left _ _).trans (a.script.trace.cost.1.trans b₀.venue.cap)
  refine ⟨l,r,b₀.limited d₀ p₀ c₀ z₀' n,b₀.compressed d₀ p₀ c₀ z₀',
    b₀.extras d₀ p₀ c₀,?_⟩
  rw [blue_card]
  exact ((b₀.exceptions d₀ p₀ c₀ true).trans (b₀.night d₀ p₀ c₀)).trans (by omega)

end NR15.Root.Loom
