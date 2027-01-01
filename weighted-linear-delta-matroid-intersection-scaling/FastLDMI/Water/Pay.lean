import FastLDMI.Water.Amount

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Water
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}


open Orchard Hunt.Code
variable {c₀ c₁ : ℕ} {Z₄ : V → Matrix V V K}


local notation "old₀" => (Rise.crown h q l f x)
local notation "ζ₀" => (Amber.released M D C h q l f x)

/-- One local equation corresponds to one page of the actual replay.
    Both signed terms telescope along the chosen branch. -/
theorem equation (w : Frame M R P Q D E C h q L l f x B)
    (a : (p:ℤ) = Meter.cost M (M^2) R C x₀ y l)
    (b : (z:ℤ) = Brook.bill M R E.card D C Q.mate j x₀ y l)
    (level : ℕ) (u : ℤ) :
    amount M R level D E C Q.mate j old₀ y (l+u) =
      amount M R level D E C Q.mate j x x₀ u + ↑ζ₀ + (p:ℤ) + (z:ℤ) := by
  have d := Balance.used M R E.card D C Q.mate j x₀ y l
  rw [← a,← b] at d
  unfold amount debit gap
  rw [Balance.split_raised w.branch Q.mate j x₀ y,
    Balance.fork_net w.branch w.big.size R D x₀ y,Amber.released_eq,add_assoc _ (p:ℤ),d]
  ring

local notation "S₀" => (answers F Z₂)

theorem final_page (w : Frame M R P Q D E C h q L l f x B)
    (g : j ∈ C) (s : Children (Fintype.card V+1) P Q C x B S₀ Y₂)
    (a : (p:ℤ) = Meter.cost M (M^2) R C (Small.start C x S₀) y l)
    (b : (z:ℤ) = Brook.bill M R E.card D C Q.mate j (Small.start C x S₀) y l)
    (level : ℕ) :
    budget M R level D C x (siblings C x.m none) F + ↑(ζ₀+p+z : ℕ) ≤
      amount M R level D E C Q.mate j old₀ y l := by
  have d := equation w a b level 0
  rw [add_zero] at d
  rw [siblings,sum_budget s,d,amount]
  have := first_gap w s g
  omega

local notation "S₁" => (answers (Function.update F i x₀) Z₂)

theorem earlier (w : Frame M R P Q D E C h q L l f x B)
    (g : j ∈ part C x.m i) (m : i ∈ sons C x.m)
    (s : Children (Fintype.card V+1) P Q C x B S₁ Y₂)
    (a : (p:ℤ) = Meter.cost M (M^2) R C (Small.start C x S₁) y l)
    (b : (z:ℤ) = Brook.bill M R E.card D C Q.mate j (Small.start C x S₁) y l)
    (level : ℕ) (u : ℤ) :
    budget M R level D C x (siblings C x.m (some i)) F +
      amount M R level D E (part C x.m i) Q.mate j (Balance.old x i) x₀ u +
      ↑(ζ₀+p+z : ℕ) ≤ amount M R level D E C Q.mate j old₀ y (l+u) := by
  have k := Harbor.link w.branch s
  have e := widening (w.keep m) k.keeps k.sub g M D E Q.mate u
  rw [equation w a b level u,amount,amount,← add_assoc,join_budget m s]
  omega


end
end FastLDMI.Water
