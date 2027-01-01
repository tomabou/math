import FastLDMI.Audit.Sites.Scatter
import FastLDMI.Audit.Sites.Build

/-!
An engine is local to a set when changing a query row anywhere else
preserves its value and cost. For the concatenating load this property
is compositional. Every child evaluation sees the same input on its
own indices, and the cap lookup takes place at a child pivot.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF
variable {g : V → K} {E : Engine V K} {U : List (Entry V K)}

def Reads (s : Finset V) (E : Engine V K) :=
  ∀ f g, (∀ i ∈ s, f i = g i) → E.eval f = E.eval g

def ReadsEach (s : Finset V) (U : List (Entry V K)) :=
  ∀ e ∈ U, e.pivot ∈ s ∧ Reads s e.api

omit [Field K] [DecidableEq V] in
theorem Reads.mono (p : Reads s E) (w : s ⊆ u) : Reads u E :=
  fun f g e => p f g (fun i h => e i (w h))

omit [Field K] [DecidableEq V] in
theorem ReadsEach.cons {X : Entry V K} :
    ReadsEach s (X::U) ↔ (X.pivot ∈ s ∧ Reads s X.api) ∧ ReadsEach s U := by
  simp only [ReadsEach,List.forall_mem_cons]

omit [Field K] [DecidableEq V] in
theorem ReadsEach.load (p : ReadsEach s U) (e : ∀ i ∈ s, f i = g i) :
    loadRows f U = loadRows g U := by
  induction U with
  | nil => rfl
  | cons X U ih =>
    obtain ⟨⟨a,b⟩,q⟩ := ReadsEach.cons.mp p
    rw [loadRows,loadRows,e X.pivot a,b f g e,ih q]

omit [DecidableEq V] in
theorem ReadsEach.fill (p : ReadsEach s U) (e : ∀ i ∈ s, f i = g i) (n : ℕ) :
    fillRows n U f = fillRows n U g := by
  rw [fillRows,fillRows,p.load e]

variable [DecidableEq K]
omit [DecidableEq V] in
theorem ReadsEach.joined (p : ReadsEach s U) (o : Order (Fin n))
    (C : Board (Fin n) K) (J : List (Dag.Label (Fin n) K)) :
    Reads s (TF.joined U o C J) := by
  intro f g e
  have x := p.fill e n
  rw [fill_exact,fill_exact] at x
  simp only [TF.joined,applyAll,x]

omit [DecidableEq K] [DecidableEq V] in
theorem ReadsEach.front (p : ReadsEach s U) (e : ∀ i ∈ s, f i = g i) (n : ℕ)
    (B : Matrix V V K) (x : V) :
    setupRows n B ⟨s,x,f⟩ U = setupRows n B ⟨s,x,g⟩ U := by
  have y : owner n B ⟨s,x,f⟩ U = owner n B ⟨s,x,g⟩ U := rfl
  simp only [setupRows,y,p.fill e n]

end FastLDMI.Audit.Sites
