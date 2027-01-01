import FastLDMI.Reef.Independence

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

variable {a₀ : Cell E I K} {X Y : E → K} {q₀ : Label I K} {t₀ : Finset I}

variable {D F : Footer I K}


def mass (l : List (Cell E I K)) :=
  (l.map fun x => x.label.2.f.size + 1).sum

variable {j₀ l₀ : List (Cell E I K)}
omit [DecidableEq K] [Fintype I] [LinearOrder I] [Field K] in
theorem mass_append : mass (j₀ ++ l₀) = mass j₀ + mass l₀ := by
  simp [mass]

omit [DecidableEq K] [Fintype I] [LinearOrder I] [Field K] in
theorem mass_le (j : j₀.Sublist l₀) : mass j₀ ≤ mass l₀ := by
  induction j with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [mass,List.map_cons,List.sum_cons] at *;omega
  | cons₂ _ _ ih => simp only [mass,List.map_cons,List.sum_cons] at *;omega

omit [DecidableEq K] [Fintype I] [LinearOrder I] [Field K] in
theorem length_le (l : List (Cell E I K)) : l.length ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons _ _ ih => simp only [mass,List.length_cons,List.map_cons,List.sum_cons] at *;omega

omit [DecidableEq K] in
theorem deck_mass : mass (deck false w) = work w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨e,r⟩
    rw [deck_cons,mass_append,ih]
    simp [mass,record,face,work,Dag.Work,Function.comp_def]

theorem Group.mass_bound (h : Group C A p k s d f w T D) :
    mass (all false C w D) ≤ 60 * Fintype.card I + 28*w.length := by
  obtain ⟨z,n,l,v⟩ := h.path
  rw [all,mass_append,deck_mass]
  have b : mass (bottom (E := E) false C D) = Dag.Work D.all := by
    simp [mass,bottom,Dag.Work,Function.comp_def]
  rw [b]
  have := (v.effort h.short).1
  have := l.budget.1
  have := l.bound.1
  omega

theorem Group.replay (h : Group C A p k s d f w T D)
    (j : a₀ ∈ all false C w D) :
    Ordered (view (symbols a₀.graph) 0) ∧ a₀.label.2.stack.length ≤ 44*(Fintype.card I+1) := by
  obtain ⟨z,n,l,v⟩ := h.path
  rcases List.mem_append.mp j with u|u
  · obtain ⟨⟨e,r⟩,m,a⟩ := List.mem_flatMap.mp u
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp a
    obtain ⟨a,_,_,b,y⟩ := l.member _ _ m
    have k₁ := b.budget.2.2.2.2.2 q k
    cases b with
    | made e => exact ⟨e.ordered,k₁.trans (by omega)⟩
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp u
  exact ⟨l.valid.2.zero.paint.upper,
    ((v.effort h.short).2 q k).trans (by omega)⟩


end
end FastLDMI.Reef
