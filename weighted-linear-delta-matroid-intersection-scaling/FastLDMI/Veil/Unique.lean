import FastLDMI.Shade.Count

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

theorem real_entry {E : V → Prop} {q' : V → ℤ}
    (v : Real P E h q L τ) (w : Real Q E h q' N τ)
    (d : E i) (k : E j) : L i j = N i j := by
  induction τ generalizing E h q q' L N i j with
  | point =>
    cases v with | point a =>
      cases w with | point b =>
        rw [(a.singleton _).mp d,(a.singleton _).mp k,a.read,b.read]
  | pair =>
    cases v with | pair a =>
      cases w with | pair b =>
        rw [a.read _ _ d k,b.read _ _ d k]
  | fork l f b a ih =>
    classical
    cases v with
    | @fork _ _ _ _ _ _ _ M _ v s =>
    cases w with
    | @fork _ _ _ _ _ _ _ M' _ w t =>
      let e := Span.subtype E
      let i₀ : Subtype E := ⟨i,d⟩
      let j₀ : Subtype E := ⟨j,k⟩
      let h₀ : Subtype E := ⟨h,v.center⟩
      have m : M.submatrix (Subtype.val : Subtype E → V) (Subtype.val : Subtype E → V) =
          M'.submatrix Subtype.val Subtype.val := by
        ext r u
        change M r u = M' r u
        by_cases g : b.m r = b.m u
        · exact ih (b.m r) (s r r.property) (t r r.property) ⟨r.property,rfl⟩
            ⟨u.property,g.symm⟩
        have d₁ : M r u = 0 := by_contra fun n => g (v.low.block _ _ r.property u.property n)
        have d₂ : M' r u = 0 := by_contra fun n => g (w.low.block _ _ r.property u.property n)
        rw [d₁,d₂]
      have r := v.map e h₀ rfl
      rw [m,← w.map e h₀ rfl] at r
      exact congrFun (congrFun r i₀) j₀


end
end FastLDMI.Veil
