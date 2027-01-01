import FastLDMI.Audit.Sites.StampedCheck

/-!
Sparsely indexed form of both public splitting routines. The supplied
buffer can have arbitrary stale contents, and a lookup in every
resulting zone now costs the same four primitive operations. `keys`
and `labels` in the right hand sides are projections in the specification.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
variable [DecidableEq K] {l : List V} {D : Finset V} {z : Buffer V}
    {P : List (Card V K)} {L : List (Site V K)}

inductive SplitKeys (z : Buffer V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (l : List V) (D : Finset V) : List (Card V K) → ℕ → Prop
  | run {P n} : FreshKeys z h B k l P n →
    SplitKeys z h B k l D (cleanCards B l D P).result (n+(cleanCards B l D P).time)

theorem split_keys (z : Buffer V) {R : List (Label V K)} (q : SplitRows h B k l D R m) :
    ∃ P, SplitKeys z h B k l D P m ∧ labels P = R := by
  cases q with
  | run t =>
    obtain ⟨P,i,rfl⟩ := fresh_keys z t
    obtain ⟨_,u,w⟩ := cleanCards_exact i.exact.2 B l D
    rw [← w]
    exact ⟨_,.run i,u⟩

theorem SplitKeys.exact (q : SplitKeys z h B k l D P m) :
    SplitRows h B k l D (labels P) m ∧ Cards P := by
  cases q with
  | run t =>
    obtain ⟨i,v⟩ := t.exact
    obtain ⟨y,u,w⟩ := cleanCards_exact v B l D
    rw [u,w]
    exact ⟨.run i,y⟩

theorem indexed_fresh (z : Buffer V) (a : l = order d s) :
    Arms.DNS.Fresh d h B k s L m ↔ ∃ P, FreshKeys z h B k l P m ∧
      project (labels P) = L ∧ Named d (labels P) ∧ Cards P := by
  constructor
  · intro q
    obtain ⟨_,t,rfl,v⟩ := (fresh_iff a).mp q
    obtain ⟨P,w,rfl⟩ := fresh_keys z t
    exact ⟨_,w,rfl,v,w.exact.2⟩
  rintro ⟨P,w,rfl,_,_⟩
  exact (w.exact.1.exact a).1

theorem indexed_split (z : Buffer V) (a : l = order d s) :
    Arms.TJ.Seed.Split d h B k s D L m ↔ ∃ P, SplitKeys z h B k l D P m ∧
      project (labels P) = L ∧ Named d (labels P) ∧ Cards P := by
  constructor
  · intro q
    obtain ⟨_,t,rfl,v⟩ := split_pad a q
    obtain ⟨P,w,rfl⟩ := split_keys z t
    exact ⟨_,w,rfl,v,w.exact.2⟩
  rintro ⟨P,w,rfl,_,_⟩
  exact (w.exact.1.exact a).1

end FastLDMI.Audit.Sites
