import FastLDMI.Arms.TJ.Tree.Done

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

namespace Extended

variable [DecidableEq K]

def cost (k : ℕ) := Tree.work k k

theorem port_le (k : ℕ) : Tree.port k ≤ cost k := by
  unfold cost Tree.work Tree.port
  ring_nf
  omega

def machine (d : Axis V) (k : ℕ) : Solver V K :=
  fun p o t => Tree.Plant d p.1 p.2.1 k p.2.2.2.1 p.2.2.2.2 p.2.2.1 o t

theorem serves (d : Axis V) (k : ℕ) :
    Serves (machine (K:=K) d k) k (cost k) := by
  refine ⟨fun x y => Tree.Plant.same x y,?_⟩
  intro h B A D m x e
  obtain ⟨o,n,y,w,t⟩ := Tree.done d x e le_rfl
  have q := w.increase (port_le k)
  refine ⟨o,⟨n,y,t.trans ?_⟩,q.unique,q.rule⟩
  unfold cost
  gcongr
  omega

end Extended

end
end FastLDMI.Arms.TJ
