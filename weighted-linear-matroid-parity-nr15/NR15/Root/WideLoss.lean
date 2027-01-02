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

variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p (J₁++J₂))
    (k₂ : ∀ i ∈ G₀, J₁.length ≤ o₀ (e₀ i))
    (p₀ : Index.Presents order 0 (J₁++J₂))

include b₀ k₂ p₀

theorem Booking.shields : Protects X x J₁ G₀ seats := by
  intro i m
  obtain ⟨A,j,l,Z,e,r,w,_⟩ := (b₀.slot _ m).chart
  have h := order_get p₀ e
  have t : seats i = l := by rw [chair,←r,h]
  rw [t]
  refine ⟨w.height,w.arm,fun u d => w.prev _ ?_⟩
  obtain ⟨k,v,rfl⟩ := List.mem_iff_getElem.mp d
  have b : k < A.length := by rw [r]; exact v.trans_le (k₂ i m)
  have q : J₁[k] = A[k] := by
    rw [← List.getElem_append_left (as:=J₁) (bs:=J₂) v]
    simp only [e,List.getElem_append_left b]
    rw [List.length_append]; omega
  rw [q]; exact List.getElem_mem b

variable (d₀ : Diary X D history 0 0 x (J₁++J₂) w L A₀ U₀ r₀)
    (c₀ : Fabric X D x w v L B line (tonesAt χ price))

include d₀ c₀

theorem Booking.loss (t : Course X D x J₁ y M) :
    x.potential ≤ y.potential + quota G₀ ∧
    (shadow x).card ≤ (shadow y).card + deep := by
  have d := b₀.shields k₂ p₀
  have u := d.reserve t (b₀.sparse d₀ p₀)
  have k := b₀.venue.cap
  exact ⟨by unfold quota; omega,
    (d.black t).trans (Nat.add_le_add_left (b₀.excess d₀ p₀ c₀) _)⟩

end NR15.Root.Loom
