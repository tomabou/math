import FastLDMI.Arms.TJ.Shield.Tone

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {I : Type} [Fintype I] [LinearOrder I] {C : Board I K} {Q : I → ℤ}
    {z : ℤ} {x y : Symbol I K} {r t : Term I K} {i j k a b : I}
    {L A J w g h : Finset I} {φ ψ : I → I} {P : Script I K}
    {marks : List (Mark I K)} {tag : I × I} {v : Label I K}
    {T : List (I × I)} {S : List (Script I K)}

theorem Tone.minor (e : Tone C Q z x) (h : Coherent C Q) (j : I) :
    ∃ q, Uses Q q (x.minor (symbols C j)) := by
  by_cases v : x.f = 0
  · exact ⟨z,fun ρ η b => by simp [Symbol.minor,Term.val,v,e.term _ _ b]⟩
  by_cases u : (symbols C j).f = 0
  · exact ⟨Q j,fun ρ η b => by
      simp [Symbol.minor,Term.val,u,(h.tone j).term _ _ b]⟩
  have m := (h.tone j).term
  rw [e.head v j u] at m
  exact ⟨z,fun ρ η b => by simp [Symbol.minor,Term.val,e.term _ _ b,m _ _ b]⟩

def Voiced (Q : I → ℤ) : Script I K → Prop
  | .empty => True
  | .say t => ∃ z, Uses Q z t
  | .fork a b => Voiced Q a ∧ Voiced Q b
  | .add _ p => Voiced Q p
  | .lift _ _ p => Voiced Q p

theorem Voiced.deck (q : Voiced Q P) (e : v ∈ P.deck marks tag) :
    ∃ z, Uses Q z v.2.f := by
  induction P generalizing marks with
  | empty => simp [Script.deck] at e
  | say =>
    rw [Script.deck,List.mem_singleton] at e
    subst v
    exact q
  | fork _ _ l r =>
    rw [Script.deck,List.mem_append] at e
    exact e.elim (l q.1) (r q.2)
  | add _ _ ih | lift _ _ _ ih => exact ih q e

namespace Coherent

theorem thin (h : Coherent C Q) (p : Thin (symbols C) A x y L J P)
    (t : Uses Q z x.e) : Voiced Q P := by
  induction p with
  | done => exact ⟨_,t⟩
  | @step _ _ _ i _ _ ih => exact ⟨⟨_,(h.tone i).term⟩,ih⟩

theorem duel {H : Finset I} (h : Coherent C Q)
    (p : Duel (symbols C) A φ L g i x w j J H k P)
    (t : Tone C Q z x) : Voiced Q P := by
  induction p generalizing z with
  | dark _ v => exact h.thin v t.term
  | leaf => exact t.minor h _
  | outside _ _ _ _ v => exact h.thin v ((t.mask _).diff h _ _).term
  | @omitZero _ _ _ _ _ _ k _ _ _ _ _ _ _ _ _ ih
  | @omitTemp _ _ _ _ _ _ k _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨⟨_,(h.tone k).term⟩,ih t⟩
  | pair _ _ _ _ _ _ _ ih kh =>
    exact ⟨ih (h.tone _),kh t⟩
  | temp _ _ _ _ _ _ _ ih kh =>
    exact ⟨ih ((t.mask _).diff h _ _),kh (h.tone _)⟩

end Coherent

end Shield

end
end FastLDMI.Arms.TJ
