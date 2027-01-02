import NR15.Root.Tendered
import NR15.Root.Tour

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

def Protects (X : Finset ℕ) (x : Sheet F) (J : Net.Plan)
    (G : Finset I) (s : I → ℕ) :=
  ∀ i ∈ G, ceiling X ≤ s i ∧ (s i ∈ x.lead ∨ Dormant (s i) x) ∧
    ∀ u ∈ J, u.1 < s i ∧ u.2 < s i

variable {s₂ : I → ℕ}

theorem Protects.reserve (a : Protects X x J G₀ s₂) (b : Course X D x J y L)
    (l : Set.InjOn s₂ G₀) : G₀.card ≤ y.potential := by
  have h : G₀.image s₂ ⊆ y.lead ∪ y.live := by
    apply image_subset_iff.mpr
    intro i t
    obtain ⟨p,m,u⟩ := a _ t
    exact mem_union.mpr (m.imp (fun r => Index.early_lead b r p u)
      (fun r => (b.absent u r).1.2))
  rw [← card_image_of_injOn l]
  exact (card_le_card h).trans (card_union_le _ _)

theorem shadow_le (b : Course X D x J y L) : shadow y ⊆ shadow x := by
  intro i m
  obtain ⟨p,d⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨b.sub p,(b.ext.mono _ (b.start.1.2.leaders_iff.mp (b.sub p)).1).symm.trans d⟩

theorem Protects.black (a : Protects X x J G₀ s₂) (b : Course X D x J y L) :
    (shadow x).card ≤ (shadow y).card + (shadow x \ G₀.image s₂).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j m
  obtain ⟨w,d⟩ := mem_filter.mp m
  by_cases n : j ∈ G₀.image s₂
  · obtain ⟨i,t,rfl⟩ := mem_image.mp n
    obtain ⟨p,_,u⟩ := a _ t
    exact mem_union_left _ (mem_filter.mpr ⟨Index.early_lead b w p u,
      (b.ext.mono _ (b.start.1.2.leaders_iff.mp w).1).trans d⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨m,n⟩)

theorem shadow_eq (x : Sheet F) : (shadow x).card = ∑ i ∈ x.lead, x.black i := by
  rw [shadow,card_filter]
  apply sum_congr rfl
  intro i _
  cases h : x.ink i <;> simp [black,h]

end NR15.Root.Loom
