import FastLDMI.Window.Optimal

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {I J V K : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] [Field K]
  {r : I → ℕ} {q : J → ℕ} {b : J} {n m : ℕ} {x : V → I → K} {y : V → J → K}
  {C : J → I → K} {d : V → ℕ} {P H : Finset V}
  {u : Option (V × I)} {v : Option (V × J)} {h : V} {f : V → K}

variable {s t w : V × I → Prop} {l : I → ℕ} {j : Option (V × I)}

def preferred (d : V → ℕ) (r l : I → ℕ) : Option (V × I) → Option (V × I) → Option (V × I)
  | none,u => u
  | u,none => u
  | some a,some b => if ahead d r l a b then some a else some b

structure Insert (d : V → ℕ) (r l : I → ℕ) (s t w : V × I → Prop) : Prop where
  add : ∀ i, t i → w i
  old : ∀ i, s i → (w i ∧ r i.2 = l i.2) ∨ ∃ j, t j ∧ ¬ ahead d r l i j
  cover : ∀ i, w i → (∃ j, s j ∧ ahead d r l j i) ∨ (∃ j, t j ∧ ahead d l l j i)

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem Best.mono {g : ℕ → ℕ} (h : Best d r s u) (p : Monotone g) :
    Best d (g ∘ r) s u := by
  cases u with
  | none => exact h
  | some i =>
    exact ⟨h.1,fun j t => ⟨(h.2 _ t).1,fun v => p ((h.2 _ t).2 v)⟩⟩

namespace Insert
variable (p : Function.Injective d) (a : Insert d r l s t w)
include p a

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem left {e : V × I} (k : s e) (x : ∀ i, s i → ahead d r r e i)
    (y : ∀ i, t i → ahead d r l e i) :
    Best d l w (some e) := by
  have m := (a.old e k).resolve_right (fun ⟨j,g,h⟩ => h (y j g))
  refine ⟨m.1,fun i f => ?_⟩
  have n : ahead d r l e i := by
    rcases a.cover i f with ⟨j,g,h⟩|⟨j,g,h⟩
    · exact (x j g).then h p
    exact (y j g).then h p
  exact ⟨n.1,fun g => m.2 ▸ n.2 g⟩

omit [Fintype V] [Fintype I] [DecidableEq V] in
theorem right {e : V × I} (k : t e) (x : ∀ i, s i → ahead d l r e i)
    (y : ∀ i, t i → ahead d l l e i) :
    Best d l w (some e) := by
  refine ⟨a.add _ k,fun i f => ?_⟩
  rcases a.cover i f with ⟨j,g,h⟩|⟨j,g,h⟩
  · exact (x j g).then h p
  exact (y j g).then h p

omit [Fintype V] [Fintype I] in
theorem join (x : Best d r s u) (y : Best d l t j) :
    Best d l w (preferred d r l u j) := by
  cases u with
  | none =>
    cases j with
    | none =>
      intro i f
      rcases a.cover i f with ⟨j,g,_⟩|⟨j,g,_⟩
      · exact x j g
      exact y j g
    | some j => exact a.right p y.1 (fun i h => (x i h).elim) y.2
  | some e =>
    cases j with
    | none => exact a.left p x.1 x.2 (fun i h => (y i h).elim)
    | some j =>
      rw [preferred]
      split
      · rename_i h; exact a.left p x.1 x.2 (fun _ t => h.then (y.2 _ t) p)
      · rename_i h; exact a.right p y.1 (fun _ t => (ahead.swap h).then (x.2 _ t) p) y.2

end Insert

end
end FastLDMI.Gliding
