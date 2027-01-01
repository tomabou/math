import FastLDMI.River.Main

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

def sheet (C J : Finset V) (a : Option V) (x : Store V K) (F : V → Store V K)
    (h : V) (l : ℤ) : Page V K := ⟨C,J,a,x,F,h,l⟩

structure Opens (M R a : ℕ) (P Q : Input V K) (D E C J : Finset V) (v : Axis V) (j h : V)
    (q : V → ℤ) (L B : Matrix V V K) (l : ℤ) (f : V → K) (x : Store V K)
    (S : V → Answer V K) (Y : V → Matrix V V K)
    (a₀ : Option V) (F : V → Store V K) (x₀ : Store V K) (A : Ink V K) : Prop where
  kids : Children (Fintype.card V + 1) P Q C x B S Y
  stem : Branch P (inside C) h q L l f x.toBed B
  ready : Brook.Ready M R a D E C j
  size : v.len ≤ M^2
  attach : Outputs S (attachVal a₀ F x₀)
  keeps : Keep J C x₀ (Small.start C x S)
  sub : J ⊆ C
  less : J.card < C.card
  inlet : Inlet C J x S A.1
  tested : Tested C x S f (A.2 (probe v C h))

namespace Opens
variable (r₀ : Opens M R a P Q D E C J v j h q L B l f x S Y₂ a₀ F x₀ X₀)
include r₀

local notation "page₀" => (sheet C J a₀ x F h l)
local notation "stage₀" => (Brook.level v C J x (attachVal a₀ F x₀) (Prod.fst X₀) h (Input.mate Q) l
    (Prod.snd X₀ (probe v C h)))

theorem eq_level (u : Rows v J C X₁ X₀) :
    (page v Q.mate page₀ x₀ X₁).val = (stage₀).val ∧
    ((page v Q.mate page₀ x₀ X₁).time:ℤ) ≤
    100000 * Meter.cost M (M^2) R C (Small.start C x S) (stage₀).val.1 l := by
  have d := page_le v Q.mate page₀ x₀ X₁
  have t : startTable v page₀ X₁ = X₀.2 (probe v C h) :=
    u.trials _ (probe_in v r₀.less h)
  rw [t] at d
  obtain ⟨⟨N,g,r⟩,b⟩ := level_ok r₀.kids r₀.stem r₀.ready r₀.size
    r₀.inlet r₀.attach r₀.tested
  have e₁ : Inlet C J x S X₁.1 :=
    ⟨r₀.inlet.1,fun i p s w y k => by rw [u.contact i p s];exact r₀.inlet.2 _ p s w y k⟩
  have e := enter_ok r₀.kids e₁ r₀.attach v h r₀.stem.ordinary
  have e₀ := enter_ok r₀.kids r₀.inlet r₀.attach v h r₀.stem.ordinary
  have a := level_ok r₀.kids r₀.stem r₀.ready r₀.size e₁ r₀.attach r₀.tested
  have k : (Brook.level v C J x (attachVal a₀ F x₀) X₁.1 h Q.mate l
      (X₀.2 (probe v C h))).val = (stage₀).val := by
    simp only [Brook.level,bind_val,e.1,e₀.1]
  refine ⟨d.1.trans k,?_⟩
  have z := a.2
  rw [k] at z
  have y := d.2
  have := first_cost r.shift r₀.stem.positive M R
  have := r₀.size
  change (page v Q.mate page₀ x₀ X₁).time ≤ 100*(v.len+1)+
    (Brook.level v C J x (attachVal a₀ F x₀) X₁.1 h Q.mate l
      (X₀.2 (probe v C h))).time at y
  omega
end Opens


end
end FastLDMI.River
