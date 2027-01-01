import FastLDMI.Veil.Unique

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

def Value (c : Shade.Stamp V K) (i : V) (f : V → K) : Prop :=
  i ∈ c.scope ∧ ∃ (P : Input V K) (q : V → ℤ) (L : Matrix V V K),
    Real P (inside c.scope) c.hub q L c.twig ∧
      ∀ j, f j = if j ∈ c.scope then L i j else 0

theorem Value.unique {g : V → K} (w : Value c i f) (u : Value c i g) : f = g := by
  obtain ⟨a,P,q,L,k,h⟩ := w
  obtain ⟨_,Q,q',M,s,t⟩ := u
  ext j; rw [h,t]; split
  · exact real_entry k s a (by assumption)
  rfl

theorem value (p : Valid P J X L) (i : V) :
    Value ⟨band X i,X.m i,X.nodes (X.m i)⟩ i (L i) := by
  refine ⟨in_band.mpr rfl,P,X.q,L,?_,?_⟩
  · simp only [band_def];exact p.real i
  intro j
  simp only [in_band]
  split
  · rfl
  rename_i g
  exact p.block.zero (Ne.symm g)

theorem value_at (a : Step P J X L o Y M) (k : i ∈ o.scope) :
    Value ⟨o.scope,o.hub,Y.nodes o.hub⟩ i (M i) := by
  have d := value a.valid i
  rw [step_in a k,(a.scope _).mp k] at d
  exact d

theorem same_selected (u : Extracted P J X L r Y M) (D : Finset V) (φ : Finset V → Bool)
    (a : X.m i = X.m j) :
    Y.m i = Y.m j ∧ selected φ (spine D i Y) = selected φ (spine D j Y) := by
  induction u with
  | nil _ g => exact ⟨a,by rw [visit_nil g,visit_nil g]⟩
  | @snoc r W B Y M o w t ih =>
    refine ⟨t.finer ih.1,?_⟩
    by_cases b : i ∈ o.scope
    · rw [visit_in t D b,visit_in t D ((t.closed ih.1).mp b),Shade.put,Shade.put]
      split
      · simp only [selected,List.find?_cons]; split
        · rfl
        exact ih.2
      exact ih.2
    rw [visit_out t D b,visit_out t D (mt (t.closed ih.1).mpr b)]
    exact ih.2


end
end FastLDMI.Veil
