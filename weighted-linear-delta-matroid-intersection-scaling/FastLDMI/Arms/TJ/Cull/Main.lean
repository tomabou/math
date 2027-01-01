import FastLDMI.Arms.TJ.Cull.Cost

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
def worker (o : Order I) : Worker I K
  | (C,A,L,φ,J,ψ,U,tag,P),y,t =>
    Pay.hand o C A L φ J ψ U tag P = ⟨y,t⟩

theorem worker_det (o : Order I) : (worker (K:=K) o).Deterministic := by
  rintro ⟨C,A,L,φ,J,ψ,U,tag,P⟩ y z s t e f
  exact Measured.mk.inj (e.symm.trans f)

theorem handles (o : Order I) : Handles (worker (K:=K) o) 300 := by
  refine ⟨worker_det _,?_⟩
  intro C A L φ i j J ψ P p q U
  obtain ⟨u,b⟩ := Pay.hand_spec o p q U
  refine ⟨_,⟨_,rfl,b.trans ?_⟩,u.toValid⟩
  ring_nf
  omega

/-- The domain condition A ⊆ L is inherited from the state invariant.
Both list heads and the end markers are read by the interpreter. -/
def machine (o : Order I) : Machine I K
  | (C,A,L,φ,U,T,S),y,t => A ⊆ L ∧ Pay.Walk o C A L φ U T S y t

theorem machine_det (o : Order I) : (machine (K:=K) o).Deterministic := by
  rintro ⟨C,A,L,φ,U,T,S⟩ y z s t ⟨a,e⟩ ⟨_,f⟩
  exact e.unique f a

theorem serves (o : Order I) : Serves (machine (K:=K) o) 300000 := by
  refine ⟨machine_det _,?_⟩
  intro C A L φ T J ψ S p d e U
  obtain ⟨x,t,u,m,g⟩ := Pay.solve o p d e U
  exact ⟨x,⟨_,⟨p.sub,u⟩,m⟩,g.toValid⟩

end Cull

end
end FastLDMI.Arms.TJ
