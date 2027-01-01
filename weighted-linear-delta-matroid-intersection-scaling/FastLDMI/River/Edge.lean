import FastLDMI.River.Page

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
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
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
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
variable [DecidableEq K]

variable {r r' : Page V K} {rs rs' rs₀ : List (Page V K)} {p₀ p₁ p₂ p₃ : ℕ} {z₀ z₁ z₂ : ℕ}
open Current


structure Edge (M a : ℕ) (D E : Finset V) (v : Axis V) (μ : V → V)
    (J : Finset V) (x : Store V K) (A : Ink V K) (r : Page V K)
    (C : Finset V) (y : Store V K) (B : Ink V K) (l : List (Current.Entry V K))
    (p z : ℕ) : Prop where
  prev : r.previous = J
  here : r.scope = C
  sub : J ⊆ C
  strict : J.card < C.card
  sound : ∀ X, Rows v J C X A → (page v μ r x X).Ensures (fun q => q = (y,l)) (100000*p)
  line : Current.Line true M a D E J x C y l z
  block : Stays C (applyAll l)
  exit : B = move (applyAll l) A

inductive Flow (M a : ℕ) (D E : Finset V) (v : Axis V) (μ : V → V) :
    Finset V → Store V K → Ink V K → List (Page V K) →
    Finset V → Store V K → Ink V K → List (Current.Entry V K) → ℕ → ℕ → Prop
  | one {J x A r C y B l p z} :
      Edge M a D E v μ J x A r C y B l p z →
      Flow M a D E v μ J x A [r] C y B l p z
  | more {J x A r I u B l p z rs C y H k q t} :
      Edge M a D E v μ J x A r I u B l p z →
      Flow M a D E v μ I u B rs C y H k q t →
      Flow M a D E v μ J x A (r::rs) C y H (l++k) (p+q) (z+t)

namespace Flow

theorem append (s : Flow M a D E v μ J x X₀ rs I x₀ X₁ l₀ p₀ z₀)
    (t : Flow M a D E v μ I x₀ X₁ rs' C y X₂ l₁ p₁ z₁) :
    Flow M a D E v μ J x X₀ (rs++rs') C y X₂ (l₀++l₁) (p₀+p₁) (z₀+z₁) := by
  induction s with
  | one w => exact .more w t
  | more w _ ih =>
    rw [List.cons_append,List.append_assoc,Nat.add_assoc,Nat.add_assoc]
    exact .more w (ih t)

theorem head (s : Flow M a D E v μ J x X₀ (r::rs) C y X₁ l₀ p₀ z₀) :
    r.previous = J := by
  cases s with
  | one e | more e => exact e.prev

theorem single (s : Flow M a D E v μ J x X₀ [r] C y X₁ l₀ p₀ z₀) :
    Edge M a D E v μ J x X₀ r C y X₁ l₀ p₀ z₀ := by
  cases s with
  | one e => exact e
  | more _ t => cases t

end Flow


end
end FastLDMI.River
