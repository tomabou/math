import NR15.Root.Dispatch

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

variable {A₀' : Index.Archive F} {mask : Mem Bool} {α β : Index.World}
local notation "board" => Index.depart n mask order J₁.length J₂.length τ A₀'
local notation "kit" => dispatch P a board g₁ o₀ r₁ L₀ pre E₁
local notation "packet" => assembled kit A₁'

variable (b₀ : Programmed K owner f ρ G₀ e₀ o₀ R V X D v η x p (J₁++J₂) W₀ χ)
    (k₂ : ∀ i ∈ G₀, J₁.length ≤ o₀ (e₀ i))
    (p₀ : Index.Presents order 0 (J₁++J₂))
    (c₀ : InitialColors X D x v P a line (tonesAt χ price))
    (z₀' : Stack.Lists g₁ (G₀.image e₀))
    (d₀ : Cold g₁ o₀)
    (h₁ : Folders e₀ owner η E₁)
    (r₃ : Reading pre b a P (x.named ∪ D) v e₀ χ)
    (m₃ : Windowed X x r₁ L₀)
    (u₀' : Index.Active n X D σ h x α A₀'.1 c)
    (m₁ : Index.Shown D x mask)
    (h₂ : A₀'.1.2.2.1 = 0)
    (p₁ : Itinerary X D σ τ x J₁ J₂)
    (l₁ : x.free + x.lead.card ≤ n)

def issueCost (h n c : ℕ) (σ τ : Schema) (q r p d i j : ℕ) :=
  travelCost h n c σ τ p d q r i j + sendCost q d (i+j)

local notation "limit" => issueCost h n c σ τ (Fintype.card I) (Finset.card (Spine.dark χ univ)) (quota G₀) (darkQuota χ G₀) (List.length J₁) (List.length J₂)

include b₀ k₂ p₀ z₀' c₀ u₀' h₂ m₁ m₃ h₁ r₃
theorem Programmed.tour_cost (s : Index.Series X D A₁'.2 0 0 x (J₁++J₂) w L)
    (t : Index.Active n X D τ h w β A₁'.1 c₁)
    (m : Index.More A₀'.1.2.2 A₁'.1.2.2 L)
    (d : l + Index.allowance h σ y c₂ + Index.allowance h τ w c₁ ≤
      3+n + Index.allowance h σ x c + 2*Index.rate h σ*J₁.length +
        Index.allowance h τ y c₂ + 2*Index.rate h τ*J₂.length)
    (w : Course X D x J₁ y M) :
    l ≤ travelCost h n c σ τ (quota G₀) deep nfull (nblack).card J₁.length J₂.length := by
  obtain ⟨f,_⟩ := assemble (E₁:=E₁) (L₀:=L₀) (r₁:=r₁) (pre:=pre) (mask:=mask)
    (order:=order) (g₁:=g₁) (o₀:=o₀) c₀ b₀.full.issued h₂ m u₀' t s.course
  obtain ⟨_,_,_,r⟩ := diary s
  obtain ⟨b,g⟩ := b₀.book.loss k₂ p₀ r f w
  exact travel_bound d b g
    ((Nat.le_add_right _ _).trans (w.script.trace.cost.1.trans b₀.book.venue.cap))
    ((card_le_card (shadow_le w)).trans (b₀.book.count_black r p₀ f))

end NR15.Root.Loom
