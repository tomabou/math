import NR15.Root.ExactSide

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
variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p J)
    (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
    (p₀ : Index.Presents order 0 J)
    (c₀ : Fabric X D x w v L B line (tonesAt χ price))
    (v₁ : Reading pre b (base B) (input B) (x.named ∪ D) v e₀ χ)
    (z₀' : Stack.Lists g₁ (G₀.image e₀))

local notation "tokens" => Sheet.sequence x w v η L
local notation "ret" => response history o₀ v e₀
local notation "hit" => prizes B history o₀ order J.length
local notation "awards" => medals B g₁ hit E₀

include b₀ d₀ p₀ c₀ v₁ z₀'

theorem Booking.flourish (a : Sampled X x r₁ L₀)
    (g : Normal K owner univ f ρ tokens)
    (n : (tokens).length + 1 = Fintype.card I)
    (r : Wires.Reach e₀ owner tokens awards) :
    Wires.Honors K owner f ρ G₀ e₀ χ price b tokens (enclose pre awards) ret
      (formula history o₀ r₁ L₀) := by
  have t (k) (m : k ∈ G₀) := b₀.record d₀ p₀ c₀ m
  have d : Holding K owner f G₀ e₀ tokens ret hit := fun k m => ⟨_,_,t k m⟩
  have w := c₀.preceded v₁ η
  have e (k) (m : k ∈ G₀) (j) (y : j ∈ G₀) := b₀.quiet d₀ p₀ m y
  refine ⟨g,n,w,⟨r.support⟩,c₀.exact v₁ d z₀' ?_ (fun _ m _ l => e _ m _ l),
    priority (fun _ m => b₀.prior d₀ p₀ m),
    fun _ m => (t _ m).length,fun _ m => (t _ m).valid,
    fun _ m => (t _ m).only,
    fun _ m h => (t _ m).correction (Bool.eq_false_iff.mp h),
    fun _ m _ _ l => e _ m _ l,?_,?_,?_⟩
  · intro k m
    exact ⟨_,(b₀.received d₀ p₀ m).bounds.2.2.1,rfl,rfl⟩
  · intro k m h
    exact ((t _ m).tint (Z₀:=enclose pre awards) w (Bool.eq_false_iff.mp h.1) h.2).1
  · intro k m h
    exact ((t _ m).tint (Z₀:=enclose pre awards) w (Bool.eq_false_iff.mp h.1) h.2).2
  intro k m l y _ _ v
  exact b₀.jump d₀ p₀ c₀ m a y v


end NR15.Root.Loom
