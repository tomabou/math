import FastLDMI.Veil.Residual

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Veil
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}
open Unroll
variable {s v w : List (Shade.Stamp V K)} {c : Shade.Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Shade

def Represents (d : Option (Shade.Stamp V K)) (i : V) (f g : V → K) :=
  match d with
  | none => g = f
  | some c => Value c i g

theorem select_off (a : Step P J X L o Y M) (D : Finset V) (e : φ o.scope = false)
    (i : V) : selected φ (spine D i Y) = selected φ (spine D i X) := by
  by_cases k : i ∈ o.scope
  · rw [visit_in a D k,Shade.put]
    split <;> simp [selected,List.find?_cons,e]
  rw [visit_out a D k]

theorem select_on (a : Step P J X L o Y M) (b : Shade.Closed D φ)
    (e : φ o.scope = true) (k : i ∈ o.scope) :
    selected φ (spine D i Y) = some ⟨o.scope,o.hub,Y.nodes o.hub⟩ := by
  rw [visit_in a D k,Shade.put,if_pos (b.empty e)]
  simp [selected,List.find?_cons,e]

theorem rows (u : Extracted P J X L r Y M) (b : Shade.Closed D φ) (i : V) :
    Represents (selected φ (spine D i Y)) i (L i) (residual φ r M i) := by
  induction u with
  | nil _ d =>
    rw [visit_nil d]
    simp [Represents,selected,residual]
  | @snoc r W B Y M o w g ih =>
    cases e : φ o.scope with
    | false => rw [select_off g _ e,kept g e];exact ih
    | true =>
      by_cases k : i ∈ o.scope
      · rw [select_on g b e k,full (.snoc w g) b (by rw [step_in g k];exact e)]
        exact value_at g k
      rw [visit_out g _ k,away w g e k];exact ih

theorem unchanged (u : Extracted P J X L r Y M) (b : Shade.Closed D φ)
    (d : selected φ (spine D i Y) = none) : residual φ r M i = L i := by
  have e := rows u b i
  rw [d] at e; exact e

theorem shared (u : Extracted P J X L r Y M) (b : Shade.Closed D φ)
    (d : selected φ (spine D i Y) = some c) : Value c i (residual φ r M i) := by
  have e := rows u b i
  rw [d] at e; exact e


end
end FastLDMI.Veil
