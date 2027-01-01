import FastLDMI.Arms.TJ.Cull.Combine

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

def overhead := steps [
  .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,
  .read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.read,.read,.read,.jump,.write,.write]

/-- Replay the comparison pass, retaining the states after every probe.
The thinning code reads the stored script P. The replayed script Q does
not have to be compared to P. On a genuine recording they coincide. -/
inductive Walk (o : Order I) (C : Board I K) (A : Finset I) : Finset I → (I → I) →
    Finset I → List (I × I) → List (Script I K) → Reply I K → ℕ → Prop
  | stop {J ψ U} : Walk o C A J ψ U [] [] (table o (idle A J ψ U) []).result
      ((table (K:=K) o (idle A J ψ U) []).time+overhead)
  | more {L φ U i j P J ψ Q n T S x m} :
      ExecProbe o (symbols C) A L φ i j J ψ Q n →
      Walk o C A J ψ (hand o C A L φ J ψ U (i,j) P).result.free T S x m →
      Walk o C A L φ U ((i,j)::T) (P::S)
        (combined o ψ (hand o C A L φ J ψ U (i,j) P).result x).result
        (n+(hand o C A L φ J ψ U (i,j) P).time+m+
          (combined o ψ (hand o C A L φ J ψ U (i,j) P).result x).time+overhead)

variable {x y : Reply I K}

theorem Walk.unique (p : Walk o C A L φ U T S x n) (q : Walk o C A L φ U T S y m)
    (h : A ⊆ L) : x = y ∧ n = m := by
  induction p generalizing y m with
  | stop => cases q; exact ⟨rfl,rfl⟩
  | more e f ih =>
    cases q with
    | more e' f' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e.identical e' h
      obtain ⟨rfl,rfl⟩ := ih f' (e.live h)
      exact ⟨rfl,rfl⟩

def bound (I : Type) [Fintype I] (T : List (I × I)) (S : List (Script I K)) :=
  300000*(Fintype.card I+1)*(nodes S+T.length+1)

end Pay

end Cull

end
end FastLDMI.Arms.TJ
