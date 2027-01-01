import FastLDMI.Reef.Show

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


def mark (v : Axis I) (k : I) (ρ : I → K) (X : E → K) (x : Cell E I K) := do
  let y ← probe v k ρ X x
  let z ← Pulse.fzero y
  Pulse.join z x

def takeNext (x : Bool × Cell E I K) (r : Option (Cell E I K)) := do
  let y ← Pulse.fst x
  Pulse.test y (fun _ => Pulse.ref r) (fun _ => do
    let a ← Pulse.snd x
    Pulse.ref (some a))

def choose (v : Axis I) (k : I) (ρ : I → K) (X : E → K) (w : List (Cell E I K)) :=
  Pulse.roll w (mark v k ρ X) none takeNext

def Choice {A : Type} (f : A → K) (w : List A) : Option A → Prop
  | .none => Hush f w
  | .some a => First f a w

omit [Fintype I] in
theorem choose_ok (v : Axis I) (k : I) (ρ : I → K) (X : E → K) (w : List (Cell E I K)) :
    Choice (score k ρ X) w (choose v k ρ X w).val ∧
      (choose v k ρ X w).time ≤ 3+40*mass w := by
  induction w with
  | nil => exact ⟨hush_nil,le_rfl⟩
  | cons x w ih =>
    have h := probe_ok v k ρ X x
    simp only [choose,Pulse.roll,mark,takeNext,Pulse.bind_val,Pulse.bind_time,
      Pulse.join,Pulse.fst,Pulse.snd,Pulse.test_val,Pulse.test_time,Pulse.ref_val,Pulse.ref_time,
      Pulse.fzero,decide_eq_true_eq,h.1,mass,List.map_cons,List.sum_cons] at ih ⊢
    by_cases m : score k ρ X x = 0
    · rw [if_pos m,if_pos m]
      refine ⟨?_,by omega⟩
      cases z : (Pulse.roll w _ _ _).val with
      | none => rw [z] at ih;exact hush_cons.mpr ⟨m,ih.1⟩
      | some a =>
        rw [z] at ih
        rw [←List.singleton_append]
        exact First.append.mpr (.inr ⟨by simp [m],ih.1⟩)
    rw [if_neg m,if_neg m]
    exact ⟨⟨[],_,rfl,hush_nil,m⟩,by omega⟩


end
end FastLDMI.Reef
