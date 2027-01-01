import FastLDMI.Reef.Kept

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


def Allow (f : E → Bool) (x : E → K) := ∀ i, Good (f i) (x i)
def same (l : List E) (X Y : E → K) := ∀ i ∈ l, X i = Y i

theorem Allow.on (h : Allow f X) : GoodOn f w X := fun _ _ _ => h _

theorem Allow.zero (f : E → Bool) : Allow f (0 : E → K) :=
  fun _ _ => rfl

namespace Log
variable (h : Log C A p k d f s w z n)
include h

theorem access (m : ∀ i ∈ cells A s, ρ i = η i) (o : same (w.map Prod.fst) X Y) :
    ∀ j ∈ deck b w, score k ρ X j = 0 ↔ score k η Y j = 0 := by
  induction h with
  | nil => simp [deck]
  | @cons s e r z₁ a u z a' j g ih =>
    cases j with
    | @made J ψ P v t =>
      rw [deck_cons]
      intro j q
      rcases List.mem_append.mp q with v'|v'
      · obtain ⟨j,w,rfl⟩ := List.mem_map.mp v'
        have y : j ∈ P.deck [] (p,k) := by cases b;exact w;exact t.cull.sub.subset w
        refine t.access _ _ ?_ _ y
        change ∀ i ∈ insert k _, next k ρ (X e) i = next k η (Y e) i
        intro i u
        by_cases q' : i = k
        · subst i;simp [next,o _ (.head _)]
        simp [next,q',m _ ((mem_insert.mp u).resolve_left q')]
      exact ih (fun _ a => m _ (t.subset a)) (fun _ a => o _ (.tail _ a)) j v'

theorem transfer (m : ∀ i ∈ cells A s, ρ i = η i) (o : same (w.map Prod.fst) X Y) :
    Hush (score k ρ X) (deck b w) ↔ Hush (score k η Y) (deck b w) :=
  ⟨fun t _ j => (h.access m o _ j).mp (t _ j),fun t _ j => (h.access m o _ j).mpr (t _ j)⟩

theorem shrink : cells A z ⊆ cells A s := by
  induction h with
  | nil => exact Subset.rfl
  | cons j _ ih => cases j with | made e => exact ih.trans e.subset

variable [DecidableEq E]

theorem lift (nd : (w.map Prod.fst).Nodup) (g : Allowed z.free τ) :
    ∃ ρ X, Allowed s.free ρ ∧ Allow f X ∧ Hush (score k ρ X) (deck true w) ∧
      ∀ i ∈ cells A z, ρ i = τ i := by
  induction h with
  | nil => exact ⟨τ,0,g,Allow.zero _,hush_nil,fun _ _ => rfl⟩
  | @cons s e r z₁ a u z a' j h ih =>
    obtain ⟨no,k₁⟩ := List.nodup_cons.mp nd
    cases j with
    | made e' =>
      obtain ⟨η,Y,d,v,x,b⟩ := ih k₁ g
      obtain ⟨ρ,c,q,p,j,r⟩ := e'.lift d
      have eq : same (u.map Prod.fst) (Function.update Y e c) Y :=
        fun i m => Function.update_of_ne (show i ≠ e from fun d => no (d ▸ m)) _ _
      refine ⟨ρ,Function.update Y e c,q,fun i => ?_,?_,fun i n => ?_⟩
      · by_cases a : i = e
        · subst i;simpa using p
        rw [Function.update_of_ne a];exact v _
      · rw [deck_cons,hush_append,hush_record,Function.update_self]
        exact ⟨j,(h.transfer r eq).mpr x⟩
      exact (r i (h.shrink n)).trans (b _ n)

end Log


end
end FastLDMI.Reef
