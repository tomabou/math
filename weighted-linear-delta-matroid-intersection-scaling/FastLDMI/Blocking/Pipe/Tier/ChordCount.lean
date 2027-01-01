import FastLDMI.Blocking.Pipe.Tier.ChordCorrect

/-! # A class is charged once even after repeated reservations -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}

variable {w : Bins I} {P Q : Finset I} {p₀ : Plan I K} {q₀ : LayoutPlan I K}

open RestorePlan
variable [Fintype I]


theorem replay_cost (o : Arms.Dag.Order I) (δ : ℕ)
    (p : Palette A S L w.color) (y : Layout (L \ S) w) (z : Tracks g t)
    (m : LayoutPlan.Agrees g (L \ S) w.color q₀ p₀) (l : q₀.valid g.length)
    (f : Pipe.Fits A S L p₀) (s : Sealed (fiber (L \ S) w.color) R) :
    (replay o δ A t w q₀ R).cost + R.card*(220*(δ+1)) ≤
      300*q₀.words + 1000*(o.axis.len+1) + Fintype.card I*(220*(δ+1)) := by
  induction m generalizing R with
  | base i j =>
    have e := replay_base o δ A t w i j R
    have h := Nat.mul_le_mul_right (220*(δ+1)) (card_le_univ R)
    omega
  | @add i q a _ ih =>
    cases f with
    | add _ f =>
      have k := ih l f s
      have e := replay_add o δ A t w i q R
      rw [LayoutPlan.words]
      omega
  | @put a U H x q v b eq c _ ih =>
    have k := claim_ok y (z a l.1) b eq c s
    rw [LayoutPlan.words]
    cases f with
    | put r _ h =>
      by_cases j : whole (fiber (L \ S) w.color) U ⊆ R
      · have e := (replay_skip o δ A H x q (held_none k j)).2
        have u := ih l.2 h s
        omega
      obtain ⟨xs,g,_,e,len⟩ := held_some k j
      have u := ih l.2 h (p.partition.seal r.sub s)
      have dis := (p.partition.split r.sub (grouped c) s).resolve_left j
      rw [card_union_of_disjoint dis.symm,Nat.add_mul] at u
      have a' := (replay_fetch o δ A H x q g).2
      rw [e,len] at a'
      omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
