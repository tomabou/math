import FastLDMI.River.Local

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


open Brook
variable {a₀ : Option V}

namespace Opens
variable (r₀ : Opens M R a P Q D E C J v j h q L B l f x S Y₂ a₀ F x₀ X₀)
include r₀

local notation "page₀" => (sheet C J a₀ x F h l)
local notation "stage₀" => (Brook.level v C J x (attachVal a₀ F x₀) (Prod.fst X₀) h (Input.mate Q) l
    (Prod.snd X₀ (probe v C h)))

theorem step :
    ∃ y N g l₀ p z,
      Segment M R a D E C Q j (Small.start C x S) (Isle.diagonal C (blockMap x.m Y₂))
        (x.q h) (trial C x.m S f) l y N g l₀ ∧
      Edge M a D E v Q.mate J x₀ X₀ page₀ C y (move (applyAll l₀) X₀) l₀ p z ∧
      (p:ℤ) = Meter.cost M (M^2) R C (Small.start C x S) y l ∧
      (z:ℤ) = bill M R a D C Q.mate j (Small.start C x S) y l := by
  obtain ⟨⟨N,g,r⟩,b⟩ := level_ok r₀.kids r₀.stem r₀.ready r₀.size
    r₀.inlet r₀.attach r₀.tested
  obtain ⟨z,w,t⟩ := r.line
  let m := Meter.cost M (M^2) R C (Small.start C x S) (stage₀).val.1 l
  have h : 0 ≤ m := by
    have d := first_cost r.shift r₀.stem.positive M R
    unfold m
    omega
  refine ⟨_,_,_,_,m.toNat,z,r,⟨rfl,rfl,r₀.sub,r₀.less,?_,?_,r.turn.1,rfl⟩,
    Int.toNat_of_nonneg h,t⟩
  · intro Y v
    obtain ⟨p,m₀⟩ := r₀.eq_level v
    exact ⟨p,by unfold m;omega⟩
  simpa only [List.nil_append,Nat.zero_add] using Current.Line.join (.gap r₀.keeps) w
end Opens


end
end FastLDMI.River
