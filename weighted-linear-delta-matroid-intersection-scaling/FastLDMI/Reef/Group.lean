import FastLDMI.Reef.Full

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


structure Group (C : Board I K) (A : Finset I) (p k : I) (s : State I)
    (d : E → Column I K) (f : E → Bool)
    (w : List (E × Note I K)) (T : List (I × I)) (D : Footer I K) : Prop where
  path : ∃ z n, Log C A p k d f s w z n ∧ End C A k z T D
  nodup : (w.map Prod.fst).Nodup
  short : T.length ≤ Fintype.card I

namespace Group
variable (h : Group C A p k s d f w T D)
include h

theorem sub : (all true C w D).Sublist (all false C w D) := by
  obtain ⟨z,n,a,v⟩ := h.path
  exact List.Sublist.append a.sub (v.sub.map _)

theorem quiet (a : Wave.Printed C A k s ρ) (g : GoodOn f w X)
    (q : Hush (score k ρ X) (all true C w D)) :
    Hush (score k ρ X) (all false C w D) := by
  obtain ⟨_,_,l,b⟩ := h.path
  rw [all,hush_append,hush_bottom] at q ⊢
  have v := l.quiet a g q.1
  exact ⟨v.2,b.quiet v.1.2 q.2⟩

theorem leading (a : Wave.Printed C A k s ρ) (g : GoodOn f w X)
    (q : First (score k ρ X) a₀ (all true C w D)) :
    First (score k ρ X) a₀ (all false C w D) := by
  obtain ⟨_,_,l,b⟩ := h.path
  rw [all,First.append,first_bottom] at q ⊢
  rcases q with y|⟨j,u,x,y⟩
  · exact Or.inl (l.lead a g y)
  have v := l.quiet a g j
  exact .inr ⟨v.2,u,x,b.leading v.1.2 y⟩

theorem raw (a : On C A k ρ s.left s.rep)
    (q : Hush (score k ρ X) (all false C w D)) :
    (∀ e ∈ w.map Prod.fst, Failed C d p k ρ X e) ∧
      ∀ t ∈ T, Refuted (symbols C) ρ univ t := by
  obtain ⟨_,_,l,b⟩ := h.path
  rw [all,hush_append,hush_bottom] at q
  have v := l.raw a q.1
  exact ⟨v.2,b.quiet_raw v.1 q.2⟩

theorem first (a₁ : On C A k ρ s.left s.rep)
    (q : First (score k ρ X) a₀ (all false C w D))
    (t : Replay (symbols a₀.graph) a₀.label.2.stack ∅ 0 t₀ a) :
    a ≤ t₀.card ∧
    ((∃ l e u, w.map Prod.fst = l ++ e :: u ∧ a₀.key = some e ∧
      (∀ i ∈ l, Failed C d p k ρ X i) ∧ Hit C d p k ρ X e t₀) ∨
    (a₀.key = none ∧ (∀ e ∈ w.map Prod.fst, Failed C d p k ρ X e) ∧
      FirstPair (symbols C) ρ univ T a₀.label.1 ∧
      let M := view (symbols C) ρ
      Opt M univ (M a₀.label.1.1) (M a₀.label.1.2) t₀)) := by
  obtain ⟨_,_,l,b⟩ := h.path
  rw [all,First.append,first_bottom] at q
  rcases q with y|⟨j,u,rfl,y⟩
  · obtain ⟨l,e,u,v,t',w,h,a⟩ := l.raw_first a₁ y t
    exact ⟨a,.inl ⟨l,e,u,v,t',w,h⟩⟩
  have v := l.raw a₁ j
  obtain ⟨a,q,t⟩ := b.lead_raw v.1 y t
  exact ⟨t,.inr ⟨rfl,v.2,a,q⟩⟩

end Group


end
end FastLDMI.Reef
