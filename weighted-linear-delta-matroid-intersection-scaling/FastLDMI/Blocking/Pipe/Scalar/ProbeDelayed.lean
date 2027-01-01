import FastLDMI.Blocking.Pipe.Scalar.WallBalance

/-! A probe of a delayed physical column executes the same costed operation as a plan handle, including its visibility check. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

namespace Outlet
open RestorePlan

def handle (u : Buffer V W K) (a : Aperture N V W)
    (z : Fin k → RankOne V W K) (j : Fin N) : Handle (Fin N) K k :=
  ⟨fun i => u.base (a.rows i).site (a.cols j).site,
    fun t => (z t).2 (a.cols j).site,
    fun i t => (z t).1 (a.rows i).site⟩

/-- Rows are column handles. The three accesses before unpacking the
port and query select the lens and the two entries. In the fold, the
five accesses select one packed factor, its two vectors and their cells. -/
def sample (u : Buffer V W K) (a : Aperture N V W) (z : Fin k → RankOne V W K)
    (j i : Fin N) :=
  let y := (handle u a z j).get i
  Result.mk (if opens (a.rows i) (a.cols j) then y.value else 0)
    (3*fetch1+fields 3+fields 2+callWith 2+y.cost+3*test1+pass1+produce 1)

theorem handle_value (u : Buffer V W K) (a : Aperture N V W) (i j : Fin N) :
    (handle u a u.pending.get j).denote i = u.value (a.rows i).site (a.cols j).site := by
  simp only [Handle.denote,handle,Buffer.value,delta_eq]
  congr 1
  apply sum_congr rfl
  intro t _
  exact mul_comm ..  

theorem sample_eq (u : Buffer V W K) (a : Aperture N V W) (j i : Fin N) :
    sample u a (pack u.pending).value j i =
      RestorePlan.probe (u.pending.length+1) (matrix u a j) i := by
  cases h : sample u a (pack u.pending).value j i with
  | mk y t =>
    cases z : RestorePlan.probe (u.pending.length+1) (matrix u a j) i with
    | mk y' t' =>
      have v := congrArg Result.value h
      have p := congrArg Result.value z
      have w := congrArg Result.cost h
      have r := congrArg Result.cost z
      simp only [sample,pack_value,Handle.get_value,handle_value] at v
      rw [probe_value] at p
      refine congrArg₂ Result.mk (v.symm.trans p) ?_
      simp only [sample,RestorePlan.probe,Handle.get,Handle.fold_time,List.length_finRange,
        Nat.add_mul,one_mul,fields,fetch1,callWith,sendArgs,pass1,produce,returnArgs,
        store1,readNode,test1,arith1] at w r
      omega
end Outlet

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
