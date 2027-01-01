import FastLDMI.Audit.Sites.Stamped
import FastLDMI.Audit.Sites.Edges

/-!
The sorter moves descriptors with both handles attached. Each step
performs the same test, deletion and degree updates as the queue on
list descriptors, at the same charge.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

abbrev labels (P : List (Card V K)) := P.map Card.label

inductive QueueCards (M : Fin n → Card V K) (G : Fin n → Fin n → Bool) :
    Finset (Fin n) → (Fin n → ℕ) → List (Card V K) → ℕ → Prop
  | stop {L a} : (next L a).result = none →
      QueueCards M G L a [] ((next L a).time+steps [.read,.read,.jump,.read,.jump,.write])
  | push {L a i P t} : (next L a).result = some i →
      QueueCards M G (L.erase i) (remove G a i).result P t →
      QueueCards M G L a (M i :: P)
        ((next L a).time+(remove G a i).time+t+
          steps [.read,.read,.jump,.read,.jump,.read,.read,.jump,.write,.read,.read,
            .jump,.read,.read,.read,.write,.write])

variable {G : Fin n → Fin n → Bool} {a : Fin n → ℕ}
    {L : Finset (Fin n)} {M : Fin n → Card V K}
    {P : List (Label V K)} {R : List (Card V K)}

omit [DecidableEq V] [Field K] in
theorem lift_queue (q : Pushes (fun i => (M i).label) G L a P m) :
    ∃ R, QueueCards M G L a R m ∧ labels R = P := by
  induction q with
  | stop e => exact ⟨_,.stop e,rfl⟩
  | push e _ ih =>
    obtain ⟨R,t,rfl⟩ := ih
    exact ⟨_,.push e t,rfl⟩

omit [Field K] in
theorem QueueCards.exact (q : QueueCards M G L a R m) (v : ∀ i, Indexed (M i).keys) :
    Pushes (fun i => (M i).label) G L a (labels R) m ∧ Cards R := by
  induction q with
  | stop e => exact ⟨.stop e,by simp [Cards]⟩
  | push e _ ih => exact ⟨.push e ih.1,List.forall_mem_cons.mpr ⟨v _,ih.2⟩⟩

end FastLDMI.Audit.Sites
