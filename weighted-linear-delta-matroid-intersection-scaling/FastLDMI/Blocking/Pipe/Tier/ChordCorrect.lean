import FastLDMI.Blocking.Pipe.Tier.ChordStep

/-! # The stored mask coincides with the abstract decoded one -/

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


theorem replay_ok (o : Arms.Dag.Order I) (δ : ℕ) (u : Tri A)
    (p : Palette A S L w.color) (y : Layout (L \ S) w) (z : Tracks g t)
    (m : LayoutPlan.Agrees g (L \ S) w.color q₀ p₀) (l : q₀.valid g.length)
    (f : Pipe.Fits A S L p₀) (s : Sealed (fiber (L \ S) w.color) R)
    (d : Pipe.Decode A S (fiber (L \ S) w.color) p₀ R P n) :
    (replay o δ A t w q₀ R).value = P := by
  induction m generalizing R P n with
  | base =>
    cases d
    simp only [replay,invoke_value,takeRow_pair]
  | add _ ih =>
    cases f with
    | add _ f =>
      cases d with
      | add d =>
        simp only [replay,insertOne_value,ih l f s d]
  | @put a U H x q v b eq c _ ih =>
    have k := claim_ok y (z a l.1) b eq c s
    cases f with
    | put r _ h =>
      cases d with
      | skip m d =>
        rw [(replay_skip o δ A H x q (held_none k m)).1]
        exact ih l.2 h s d
      | fetch m d j =>
        obtain ⟨xs,g,ord,e,_⟩ := held_some k m
        have h' := ih l.2 h (p.partition.seal r.sub s) j
        have sub := whole_sub S L U w.color
        have a' := descend_ok (δ:=δ) (x:=x) (H:=H) u sub ord e
        rw [(replay_fetch o δ A H x q g).1,e,h',a'.unique u d]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
