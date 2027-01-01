import FastLDMI.Blocking.Pipe.Tier.ChordBackward

/-! # Linear reconstruction cost and output length -/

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


theorem back_cost (g : Circuit I) (n : ℕ) (p : ℕ → Bool) (t : ℕ → Option I) :
    (back t g n p).value.length ≤ g.length ∧
      (back t g n p).cost ≤ 128*g.length + 5 := by
  induction g generalizing p n with
  | nil => simp only [back,List.length_nil];scalar_charges
  | cons e g ih =>
    have d := active_cost (p (n-1)) e
    simp only [back,List.length_cons]
    cases h : (active (p (n-1)) e).value with
    | none =>
      obtain ⟨x,y⟩ := ih (n-1) p
      scalar_charges
    | some q =>
      obtain ⟨a,b⟩ := q
      obtain ⟨x,y⟩ := ih (n-1) (both p a b)
      obtain ⟨u,v⟩ := addEdge_cost (t a) (t b) (back t g (n-1) (both p a b)).value
      scalar_charges

def trace (g : Circuit I) (l : List ℕ) : Result ((ℕ → Option I) × List (I × I)) :=
  let v := forward g
  let z := mark v.value.marks l
  let x := back v.value.tips g v.value.size z.value
  ⟨(v.value.tips,x.value),callWith 1 + v.cost + fields 3 + callWith 2 +
    z.cost + callWith 4 + x.cost + produce 2⟩

theorem trace_cost (g : Circuit I) (l : List ℕ) :
    (trace g l).value.2.length ≤ g.length ∧
    (trace g l).cost ≤ 256*(g.length+l.length+1) := by
  have u := forward_cost g
  have v := mark_cost (forward g).value.marks l
  obtain ⟨q,z⟩ := back_cost g (forward g).value.size
    (mark (forward g).value.marks l).value (forward g).value.tips
  simp only [trace]
  scalar_charges

theorem trace_ok (s : Circuit.sound g)
    (u : ∀ a ∈ l, a < g.length ∧ Circuit.eval g a ⊆ T) :
    Tracks g (trace g l).value.1 ∧ Inside T (trace g l).value.2 ∧
      ∀ χ, Joined χ (trace g l).value.2 ↔ Circuit.grouped g l χ := by
  obtain ⟨n,t,v⟩ := forward_ok s
  simp only [trace,n,v]
  have d : Demand g (mark (fun _ => false) l).value (· ⊆ T) := by
    intro i _ m
    rw [mark_at] at m
    exact (u _ (m.resolve_right Bool.false_ne_true)).2
  obtain ⟨a,b⟩ := back_ok s t d
  refine ⟨t,a,fun χ => (b χ).trans ?_⟩
  constructor
  · exact fun h i y => h i (u i y).1 ((mark_at ..).mpr (.inl y))
  intro h i _ m
  exact h i (((mark_at ..).mp m).resolve_right Bool.false_ne_true)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
