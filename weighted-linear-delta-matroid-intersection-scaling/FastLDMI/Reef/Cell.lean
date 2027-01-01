import FastLDMI.Reef.First

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}


structure Cell (E I K : Type) where
  key : Option E
  graph : Board I K
  label : Label I K

def feed (k : I) (ρ : I → K) (x : E → K) : Option E → I → K
  | .none => ρ
  | .some e => next k ρ (x e)

def score (k : I) (ρ : I → K) (x : E → K) (t : Cell E I K) :=
  t.label.2.f.val (feed k ρ x t.key)

def face (b : Bool) (r : Note I K) := if b then r.kept else r.raw

def record (b : Bool) (p : E × Note I K) :=
  (face b p.2).map (Cell.mk (some p.1) p.2.graph)

def deck (b : Bool) (w : List (E × Note I K)) := w.flatMap (record b)

variable {a₀ : Cell E I K} {X : E → K}
omit [DecidableEq K]

theorem deck_cons : deck b ((e,r)::w) = record b (e,r) ++ deck b w := rfl

theorem hush_record : Hush (score k ρ X) (record b (e,r)) ↔
    QuietList (next k ρ (X e)) (face b r) := Iff.trans
  (hush_map (g := fun a : Label I K => a.2.f.val (next k ρ (X e))) (l := face b r)
    (h := Cell.mk (some e) r.graph) (fun _ => rfl)) Iff.rfl

theorem first_record : First (score k ρ X) a₀ (record b (e,r)) ↔
    ∃ j, a₀ = ⟨some e,r.graph,j⟩ ∧ Leading (next k ρ (X e)) j (face b r) := by
  rw [record,first_map (h := Cell.mk (some e) r.graph) (j₀ := score k ρ X) (g := fun a : Label I K => a.2.f.val (next k ρ (X e)))
    (fun _ => rfl)]
  exact exists_congr fun _ => and_congr_right fun _ => leading

theorem hush_deck : Hush (score k ρ X) (deck b w) ↔
    ∀ e r, (e,r) ∈ w → QuietList (next k ρ (X e)) (face b r) := by
  induction w with
  | nil => simp [deck]
  | cons a t ih =>
    rcases a with ⟨e,r⟩
    rw [deck_cons,hush_append,hush_record,ih]
    constructor
    · rintro ⟨z,m⟩ e' r' h
      rcases List.mem_cons.mp h with v|v
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj v;exact z
      exact m _ _ v
    exact fun h => ⟨h _ _ (.head _),fun _ _ v => h _ _ (.tail _ v)⟩


end
end FastLDMI.Reef
