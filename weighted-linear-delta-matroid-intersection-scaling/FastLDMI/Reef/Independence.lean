import FastLDMI.Reef.Group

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


theorem Group.use [DecidableEq E] (h : Group C A p k s d f w T D) :
    Useful (Admit s f) (rate k) (all true C w D) := by
  obtain ⟨z,n,l,t⟩ := h.path
  intro a j b u
  rw [all] at u
  rcases split u with ⟨v,g,_⟩|⟨v,rfl,g⟩
  · exact l.use h.nodup _ _ _ g
  cases t with
  | @stop J ψ S y m q r =>
    obtain ⟨j₁,j₂,k₀,rfl,n⟩ := List.map_eq_append_iff.mp g
    obtain ⟨u₁,u₂,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp n
    obtain ⟨η,z₁,h₁,o⟩ := r.use _ _ _ k₀
    obtain ⟨ρ,X,u,g,d,v⟩ := l.lift h.nodup z₁
    have t := r.access.shrink r.sub
    change y.keep = _ at k₀
    rw [k₀] at t
    refine ⟨(ρ,X),⟨u,g⟩,hush_append.mpr ⟨d,?_⟩,?_⟩
    · rintro i e
      obtain ⟨j,e',rfl⟩ := List.mem_map.mp e
      exact (t _ _ v _ (List.mem_append_left _ e')).mpr (h₁ _ e')
    exact mt (t _ _ v _ (List.mem_append_right _ (.head _))).mp o

theorem Useful.first {Z : Type} {g : Z → Prop} {a : Z → E → K} (h : Useful g a l)
    (j : e ∈ l) : ∃ z, g z ∧ First (a z) e l := by
  obtain ⟨v,u,t⟩ := List.append_of_mem j
  obtain ⟨z,g,a,b⟩ := h _ _ _ t
  exact ⟨z,g,_,_,t,a,b⟩

theorem Useful.distinct {Z : Type} {g : Z → Prop} {a : Z → E → K}
    (h : Useful g a l) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    refine List.nodup_cons.mpr ⟨fun e => ?_,ih ?_⟩
    · obtain ⟨v,u,t⟩ := List.append_of_mem e
      obtain ⟨_,_,a,b⟩ := h (i::v) i u (by rw [t];rfl)
      exact b (a _ (.head _))
    intro v j w e
    obtain ⟨z,y,b,t⟩ := h (i::v) j w (by rw [e];rfl)
    exact ⟨z,y,(hush_cons.mp b).2,t⟩


end
end FastLDMI.Reef
