import NR15.Root.BoundOrder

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

structure Localized (G : Finset I) (χ : I → Bool) (e : I → ℕ)
    (pre : Leads F) (s : Wires.Flagged F) : Prop where
  total : (Wires.complete s.1).1.1 ≤ pre.1.1 + 2 * Fintype.card I
  restricted : (Wires.restricted s.1).1.1 ≤ pre.2.1 + 2 * (Spine.dark χ univ).card
  short : (Wires.plain s).1.1 ≤ pre.1.1 + 6 * (quota G + 1)
  block : (Wires.dense s).1.1 ≤ pre.2.1 + 4 * (darkQuota χ G + 1)
  extra : (outsideException G e s).card ≤ 4 * (quota G + 1)
  dark : (Spine.dark χ (outsideException G e s)).card ≤ 2 * (darkQuota χ G + 1)

theorem localize (p : Leads F) (q : Economy G₀ χ e₀ Z₀) :
    Localized G₀ χ e₀ p (enclose p Z₀) := by
  refine ⟨?_,?_,?_,?_,q.extra,q.dark⟩
  · exact (joined_size _ _).trans_le (Nat.add_le_add_left q.total _)
  · exact (joined_size _ _).trans_le (Nat.add_le_add_left q.restricted _)
  · exact (joined_size _ _).trans_le (Nat.add_le_add_left q.plain _)
  · exact (joined_size _ _).trans_le (Nat.add_le_add_left q.dense _)

structure Tendered (K : Matrix I I F) (owner : I → I) (f : I → F) (ρ : I → ℕ)
    (G : Finset I) (e : I → ℕ) (χ : I → Bool) (price : I → ℤ)
    (a : ℕ) (pre : Leads F) (W : Sequence I F) (q : I → I → F) (s : Package F) :
    Prop where
  accepted : Accepted K owner f ρ G χ W
  valid : Wires.Honors K owner f ρ G e χ price a W s.1 q s.2
  sizes : Localized G χ e pre s.1

include b₀ s₀ c₀ p₀ z₀' l₀ h₁ r₃ m₃
theorem Programmed.tendered :
    Tendered K owner f ρ G₀ e₀ χ price b pre tokens (response history o₀ v e₀)
      (Loom.send pack₀) := by
  have t := b₀.accepted s₀
  have r := l₀.reached c₀.size h₁ x w v g₁ (prizes B history o₀ order J.length)
  obtain ⟨_,_,_,d⟩ := diary s₀
  exact ⟨t,b₀.book.flourish d p₀ c₀ r₃ z₀' m₃ t.normal t.size r,
    localize pre (b₀.economy (pre:=pre) (L₀:=L₀) (r₁:=r₁) (E₁:=E₁) s₀ c₀ p₀ z₀')⟩

end NR15.Root.Loom
