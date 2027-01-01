import FastLDMI.Arms.TJ.BuildMany.Done

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

namespace Many.Extended

variable [DecidableEq K]

def cost (k : ℕ) := BuildMany.cost k

def machine (d : Axis V) (k : ℕ) : Solver V K :=
  fun x y n => BuildMany.Solve d x.1 x.2.1 k x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
    x.2.2.2.2.2.2 x.2.2.2.2.2.1 y n

theorem serves (d : Axis V) (k : ℕ) :
    Serves (machine (K:=K) d k) k (cost k) := by
  refine ⟨fun x y => BuildMany.Solve.same x y,?_⟩
  intro h B s D m l C x e
  obtain ⟨o,n,y,w,t⟩ := BuildMany.done d x e
  exact ⟨o,⟨n,y,t⟩,w⟩

end Many.Extended

end
end FastLDMI.Arms.TJ
