import NR15.Root.Programme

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

def sendCost (n d j : ℕ) := (n+1)*(11+4*d)+j

include b₀ s₀ c₀ p₀ z₀'

theorem Programmed.economy : Economy G₀ χ e₀ (limited pack₀) := by
  obtain ⟨_,_,_,d⟩ := diary s₀
  exact b₀.book.economy d p₀ c₀ z₀' s₀.course

include d₀ l₀ h₁
theorem Programmed.send :
    (sendJob F).Runs pack₀ (Loom.send pack₀) (sendCost nfull deep J.length) := by
  obtain ⟨_,_,_,d⟩ := diary s₀
  have r := b₀.economy (pre:=pre) (L₀:=L₀) (r₁:=r₁) (E₁:=E₁) s₀ c₀ p₀ z₀'
  have q := b₀.book.venue.cap
  have t := (s₀.course.script.trace.cost.1).trans q
  have h := s₀.course.script.trace.cost.2.1
  have l : x.lead.card ≤ x.potential := Nat.le_add_right _ _
  have k : g₁.1 ≤ nfull := z₀'.2.trans_le (card_image_le.trans (card_le_univ _))
  have y : (nblack).card ≤ nfull := card_le_univ _
  have a : 11*(nfull+1)+J.length ≤ sendCost nfull deep J.length := by
    unfold sendCost; rw [Nat.mul_comm 11]; exact Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _
  have f : quota G₀ ≤ nfull := Nat.sub_le ..
  have m : deep ≤ (nblack).card := Nat.sub_le ..
  refine ⟨_,⟨d₀,k.trans (by omega),?_,?_,r.total.trans (by omega),
    r.restricted.trans (by omega),r.plain.trans (by omega),r.dense.trans (by omega),?_⟩,le_rfl,rfl⟩
  · change 1+J.length+(high B-low B)+size B ≤ _
    rw [c₀.high,c₀.low,c₀.size]
    omega
  · exact ⟨_,b₀.sized s₀ l₀ c₀.size h₁,by
      rw [sendCost]
      apply le_trans _ (Nat.le_add_right _ _)
      exact Nat.mul_le_mul (by change size B ≤ _; rw [c₀.size]; omega) (by omega)⟩
  change (tally F).cycle.Runs (((B,history,order),J.length),page (B,history,order) 0)
    (page (B,history,order) J.length) (1+J.length+(high B-low B)+size B)
  rw [c₀.high,c₀.low,c₀.size]
  exact d.run B order

end NR15.Root.Loom
