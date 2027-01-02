import NR15.Root.Prizes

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

structure Sampled (X : Finset ℕ) (x : Sheet F) (a : Mem ℕ) (L : Grid F) : Prop where
  sample : ∀ i ∈ x.named, i < ceiling X → a i ∈ normal X ∧ x.cols i (a i) ≠ 0
  value : ∀ i ∈ x.named, i < ceiling X → ∀ k ∈ normal X, L i k = x.cols i k


variable (b₀ : Booking K owner f ρ G₀ e₀ o₀ R V X D v η x p J)
    (d₀ : Diary X D history 0 0 x J w L A₀ U₀ r₀)
    (p₀ : Index.Presents order 0 J)
    (c₀ : Fabric X D x w v L B line shade)
    (m₀ : k₀ ∈ G₀)

local notation "tick" => o₀ (e₀ k₀)
local notation "tokens" => Sheet.sequence x w v η L
local notation "ret" => response history o₀ v e₀
local notation "id₀" => chargeId history o₀
local notation "hit" => prizes B history o₀ order J.length

include b₀ d₀ p₀ m₀

include c₀

theorem Booking.rank (m : k₁ ∈ G₀) (t : tick < o₀ (e₀ k₁)) :
    (hit (e₀ k₀)).2.1 < (hit (e₀ k₁)).2.1 :=
  (b₀.record d₀ p₀ c₀ m₀).last.trans_le <|
    (d₀.before t (b₀.bound m).le).2.trans (b₀.record d₀ p₀ c₀ m).first

theorem Booking.alone (m : k₁ ∈ G₀) (t : (hit (e₀ k₀)).2.1 = (hit (e₀ k₁)).2.1) :
    k₀ = k₁ := by
  rcases lt_trichotomy tick (o₀ (e₀ k₁)) with h|h|h
  · exact ((b₀.rank d₀ p₀ c₀ m₀ m h).ne t).elim
  · exact b₀.inj m₀ m h
  exact ((b₀.rank d₀ p₀ c₀ m m₀ h).ne t.symm).elim

theorem Booking.jump (a : Sampled X x r₁ L₀) (m : k₁ ∈ G₀)
    (t : (hit (e₀ k₀)).2.1 < (hit (e₀ k₁)).2.1) :
    ret k₀ - Wires.jump (formula history o₀ r₁ L₀) (e₀ k₀) (e₀ k₁) • ret k₁ ∈
      priorSpan tokens ⟨_,(b₀.record d₀ p₀ c₀ m).length⟩ := by
  have d : tick ≤ o₀ (e₀ k₁) :=
    le_of_not_gt (fun z => (b₀.rank d₀ p₀ c₀ m m₀ z).asymm t)
  obtain ⟨_,_,n,l,_,_,q,_⟩ := (b₀.received d₀ p₀ m₀).bounds
  have h := b₀.received d₀ p₀ m
  obtain ⟨_,_,n',l',_⟩ := h.bounds
  have e := (d₀.before d (b₀.bound m).le).1.merge _ _ q
  obtain ⟨y,u⟩ := a.sample _ n' l'
  simp only [Wires.jump,formula,response,chargeId,a.value _ n l _ y,a.value _ n' l' _ y]
  exact h.ratio _ (b₀.record d₀ p₀ c₀ m).first n e y u

end NR15.Root.Loom
