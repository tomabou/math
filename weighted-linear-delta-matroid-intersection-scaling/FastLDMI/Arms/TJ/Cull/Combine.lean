import FastLDMI.Arms.TJ.Cull.Hand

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

variable {x y : Reply I K}

def product (ψ : I → I) (x y : Reply I K) (i : I) : Measured (Bool × K) :=
  ⟨(decide (i ∈ y.free),x.ratio i * y.ratio (ψ i)),steps [.read,.read,.read,.read,.read,.mul,.write,.write]⟩

def combined (o : Order I) (ψ : I → I) (x y : Reply I K) : Measured (Reply I K) :=
  let s := rewind x.keep []
  let t := rewind s.result y.keep
  let z := table o (product ψ x y) t.result
  ⟨z.result,s.time+t.time+z.time+steps [.read,.jump,.read,.read,.jump,.read,.read,.jump]⟩

theorem combined_spec (o : Order I) (ψ : I → I) (x y : Reply I K) :
    (combined o ψ x y).result = Result.combine ψ x y ∧
    (combined o ψ x y).time ≤ 16*x.keep.length+20*Fintype.card I+24 := by
  obtain ⟨r,t⟩ := rewind_spec x.keep []
  obtain ⟨e,f⟩ := rewind_spec x.keep.reverse y.keep
  obtain ⟨k,h⟩ := table_spec (n:=8) (f:=product ψ x y) o (x.keep ++ y.keep) y.free
    (fun i => x.ratio i * y.ratio (ψ i))
    (fun _ => ⟨⟨of_decide_eq_true,decide_eq_true⟩,rfl,le_rfl⟩)
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at r e f
  dsimp only [combined]
  rw [r,e,k]
  refine ⟨rfl,?_⟩
  change _+8 ≤ _
  omega

theorem short (l : List (Label I K)) : l.length ≤ Dag.Work l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [Dag.Work,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem small (p : Result A L φ J ψ U (P.deck [] tag) x) :
    x.keep.length ≤ P.size :=
  p.sub.length_le.trans ((short _).trans (P.work [] tag))

end Pay

end Cull

end
end FastLDMI.Arms.TJ
