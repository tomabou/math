import NR15.Root.Travel
import NR15.Root.WideLoss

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
variable (b₀ : Programmed K owner f ρ G₀ e₀ o₀ R V X D v η x p J W₀ χ)
    (s₀ : Index.Series X D history 0 0 x J w L)


variable (c₀ : Fabric X D x w v L B line (tonesAt χ price))
    (p₀ : Index.Presents order 0 J)
    (z₀' : Stack.Lists g₁ (G₀.image e₀))
    (d₀ : Cold g₁ o₀)
    (l₀ : Quoted B L)
    (h₁ : Folders e₀ owner η E₁)
    (r₃ : Reading pre b (base B) (input B) (x.named ∪ D) v e₀ χ)
    (m₃ : Sampled X x r₁ L₀)

/-- A compressed handle can use different addresses for the original normal rows. -/
structure Windowed (X : Finset ℕ) (x : Sheet F) (a : Mem ℕ) (L : Grid F) : Prop where
  seen : ∀ i ∈ x.named, i < ceiling X → ∃ k ∈ normal X, x.cols i k ≠ 0 ∧
    ∀ j ∈ x.named, j < ceiling X → L j (a i) = x.cols j k

variable (q₀' : Windowed X x r₁ L₀)
include q₀'

theorem Windowed.locate :
    ∃ r, Sampled X x r x.cols ∧
      ∀ i ∈ x.named, i < ceiling X → ∀ j ∈ x.named, j < ceiling X →
        L₀ j (r₁ i) = x.cols j (r i) := by
  choose! a h using q₀'.seen
  exact ⟨a,⟨fun i m l => ⟨(h _ m l).1,(h _ m l).2.1⟩,fun _ _ _ _ _ => rfl⟩,
    fun i m l => (h _ m l).2.2⟩

omit q₀' in
theorem corrected {z : Wires.Formula F}
    (c : Wires.Honors K owner f ρ G₀ e₀ χ price a W Z₀ q₀ z₁)
    (e : ∀ i ∈ G₀, ∀ j ∈ G₀, Wires.jump z (e₀ i) (e₀ j) = Wires.jump z₁ (e₀ i) (e₀ j)) :
    Wires.Honors K owner f ρ G₀ e₀ χ price a W Z₀ q₀ z :=
  { c with ratio := fun i m j l u v t => by rw [e i m j l]; exact c.ratio i m j l u v t }


include b₀ s₀ c₀ p₀ z₀' l₀ h₁ r₃
theorem Programmed.deliver :
    Tendered K owner f ρ G₀ e₀ χ price b pre tokens (response history o₀ v e₀)
      (Loom.send pack₀) := by
  obtain ⟨r,h,ww⟩ := q₀'.locate
  have g := b₀.tendered s₀ c₀ p₀ z₀' l₀ h₁ r₃ h
  obtain ⟨_,_,_,d⟩ := diary s₀
  refine ⟨g.accepted,?_,g.sizes⟩
  apply corrected g.valid
  intro i m j l
  obtain ⟨_,_,r₁',t₁,_⟩ := (b₀.book.received d p₀ m).bounds
  obtain ⟨_,_,r₂',t₂,_⟩ := (b₀.book.received d p₀ l).bounds
  change Wires.jump (formula history o₀ r₁ L₀) _ _ =
    Wires.jump (formula history o₀ r x.cols) _ _
  simp only [Wires.jump,formula,chargeId,ww _ r₂' t₂ _ r₁' t₁,ww _ r₂' t₂ _ r₂' t₂]

end NR15.Root.Loom
