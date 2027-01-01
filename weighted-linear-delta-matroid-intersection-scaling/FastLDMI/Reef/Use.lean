import FastLDMI.Reef.Lift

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


def Admit (s : State I) (f : E → Bool) (x : (I → K) × (E → K)) :=
  Allowed s.free x.1 ∧ Allow f x.2

def rate (k : I) (x : (I → K) × (E → K)) := score k x.1 x.2

variable [DecidableEq E]

theorem Allow.change (a : Allow f Y) (b : Good (f e) c) : Allow f (Function.update Y e c) := by
  intro i
  by_cases h : i = e
  · subst i;simpa using b
  rw [Function.update_of_ne h];exact a _

theorem Log.use (h : Log C A p k d f s w z n) (nd : (w.map Prod.fst).Nodup) :
    Useful (Admit s f) (rate k) (deck true w) := by
  induction h with
  | nil _ =>
    rintro r x t h
    simp [deck] at h
  | @cons s e r z₁ a u z a' j h ih =>
    obtain ⟨no,k₁⟩ := List.nodup_cons.mp nd
    cases j with
    | @made J ψ P v q =>
      intro l a t m
      rw [deck_cons] at m
      rcases split m with ⟨_,y,_⟩|⟨w,rfl,j'⟩
      · obtain ⟨a₁,a₂,t₁,rfl,n⟩ := List.map_eq_append_iff.mp y
        obtain ⟨x,u,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp n
        obtain ⟨ρ,c,t,y,z,x⟩ := q.needed t₁
        refine ⟨(ρ,Function.update 0 e c),⟨t,(Allow.zero _).change y⟩,?_,?_⟩
        · rintro i b
          obtain ⟨j,v,rfl⟩ := List.mem_map.mp b
          simpa [rate,score,feed] using z j v
        simpa [rate,score,feed] using x
      obtain ⟨⟨η,Y⟩,⟨u₁,v₁⟩,z₁,x⟩ := ih k₁ _ _ _ j'
      obtain ⟨ρ,c,t,p,q₁,r⟩ := q.lift u₁
      have eq : same (u.map Prod.fst) (Function.update Y e c) Y :=
        fun i m => Function.update_of_ne (show i ≠ e from fun d => no (d ▸ m)) _ _
      have m₀ := h.access (b := true) r eq
      rw [j'] at m₀
      refine ⟨(ρ,Function.update Y e c),⟨t,v₁.change p⟩,hush_append.mpr ⟨?_,?_⟩,?_⟩
      · apply hush_record.mpr
        simpa [face,tag] using q₁
      · exact fun _ n => (m₀ _ (List.mem_append_left _ n)).mpr (z₁ _ n)
      exact mt (m₀ _ (List.mem_append_right _ (.head _))).mp x


end
end FastLDMI.Reef
