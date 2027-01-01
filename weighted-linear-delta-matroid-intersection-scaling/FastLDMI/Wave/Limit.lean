import FastLDMI.Wave.Budget

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}


def Good (y : Bool) (c : K) := y = false → c = 0

theorem enabled (d : k ∉ s.free) (n : Allowed (step k s.free y) ρ) : Good y (ρ k) :=
  fun b => n _ (by simp [b,step,d])

theorem allowed (a : Allowed s.free ρ) (m : Good y c) :
    Allowed (step k s.free y) (next k ρ c) := by
  intro i u
  by_cases q : i = k
  · subst i
    simp only [next,Function.update_self]
    exact m (Bool.eq_false_iff.mpr fun b => u (mem_step.mpr (.inr ⟨rfl,b⟩)))
  simp only [next,Function.update_of_ne q]
  exact a _ (fun h => u (sub_step h))

def limit (U : Finset I) (ρ : I → K) (i : I) := if i ∈ U then ρ i else 0

theorem limit_allowed : Allowed U (limit U ρ) := fun _ m => if_neg m

theorem allowed_fits (a : Allowed s.free ρ) : Fits A s ρ := fun _ _ d => a _ d

theorem Fits.eq (a : Fits A s ρ) (i) (m : i ∈ cells A s) :
    ρ i = limit s.free ρ i := by
  by_cases e : i ∈ s.free
  · exact (if_pos e).symm
  exact (a _ m e).trans (if_neg e).symm

theorem Fits.agree (a : Fits A s ρ) (c : K) (i) (m : i ∈ insert k (cells A s)) :
    next k ρ c i = next k (limit s.free ρ) c i := by
  by_cases d : i = k
  · subst i; simp [next]
  rw [next,next,Function.update_of_ne d,Function.update_of_ne d]
  exact a.eq _ ((mem_insert.mp m).resolve_left d)

theorem Valid.fresh (a : Valid C A k s) (i) (m : i ∈ cells A s) :
    next k ρ c i = ρ i := Function.update_of_ne (show i ≠ k from fun d => a.gap (d ▸ m)) _ _


end
end FastLDMI.Wave
