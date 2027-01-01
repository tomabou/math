import FastLDMI.Audit.Sites.StampedQueue
import FastLDMI.Audit.Sites.Pour

/-!
The scan supplies a dictionary for each output, including the residue.
We account for these dictionaries in the original `cardTable` loop.
They remain accessible after ordering the active sites.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
variable [DecidableEq K] {l r : List V} {z : Buffer V}
    {P : List (Label V K)} {R : List (Card V K)} {a : Entries V}

inductive InspectKeys (z : Buffer V) (h : V → V) (B : Matrix V V K) (l : List V) (f : V → K) :
    Index V K l.length → ℕ → Prop
  | go {R y t p r} : p = pack h B f l →
    r = cardTable z p.result.1 R y →
    FastLDMI.Scan.Compute (localAxis _) p.result.2 R y t →
      InspectKeys z h B l f r.result
        (scanInit l.length + p.time + t + r.time +
          steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write])

theorem inspect_keys (z : Buffer V) {C : Chart V K l.length} (q : InspectRows h B l f C j) :
    ∃ Q, InspectKeys z h B l f Q j ∧ Q.chart = C := by
  cases q with
  | @go R y t p w e v r =>
    subst w
    have hq := cardTable_exact z p.result.1 R y
    rw [← hq.2.2]
    exact ⟨_,.go e rfl r,hq.2.1⟩

theorem InspectKeys.exact {Q : Index V K l.length} (q : InspectKeys z h B l f Q j) :
    InspectRows h B l f Q.chart j ∧ Q.Ok := by
  cases q with
  | @go R y t p w e v r =>
    subst w
    have hq := cardTable_exact z p.result.1 R y
    rw [hq.2.1,hq.2.2]
    exact ⟨.go e rfl r,hq.1⟩

inductive PourKeys (z : Buffer V) (h : V → V) (B : Matrix V V K) (l : List V) (f : V → K) :
    List (Card V K) → Entries V → ℕ → Prop
  | run {Q j G a P k} : InspectKeys z h B l f Q j →
      G = links B Q.chart → a = initial G.result Q.live →
      QueueCards Q.entries G.result Q.live a.result P k →
      PourKeys z h B l f P Q.extra
        (j+G.time+a.time+k+
          steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.read,
            .jump,.read,.write,.write])

theorem pour_keys (z : Buffer V) (q : PourRows h B l f P r m) :
    ∃ R a, PourKeys z h B l f R a m ∧ labels R = P ∧ a.rows = r := by
  cases q with
  | run e v w t =>
    obtain ⟨Q,b,rfl⟩ := inspect_keys z e
    obtain ⟨L,y,rfl⟩ := lift_queue (M:=Q.entries) t
    exact ⟨_,_,.run b v w y,rfl,rfl⟩

theorem PourKeys.exact (q : PourKeys z h B l f R a m) :
    PourRows h B l f (labels R) a.rows m ∧ Cards R ∧ Indexed a := by
  cases q with
  | run e v w t =>
    obtain ⟨u,b⟩ := e.exact
    obtain ⟨p,y⟩ := t.exact b.1
    exact ⟨.run u v w p,y,b.2⟩

end FastLDMI.Audit.Sites
