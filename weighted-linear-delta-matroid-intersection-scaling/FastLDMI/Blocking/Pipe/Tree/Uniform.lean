import FastLDMI.Blocking.Pipe.Tree.Fee

/-! The deterministic ordinary tree-terminal program, including its choice of grid, finite embedding and actual stopping test. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Boarding
namespace Format
variable {N n p m r C k b a G L w t i j u v e s H : ℕ}
   {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}
   {K : Type} [Field K] [DecidableEq K] {ε ξ η σ τ : ℝ}

variable {z : Kit}

open Scaling
variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

def Kit.task (z : Kit) (tt : Axis T) (ll : Axis I) : Arms.Query.Ordinary T I K :=
  fun input out time =>
    let p := 2*ll.len + tt.len
    let G := input.2.2
    ∃ t, Transport tt ll z.kernels (schedule z p G) (Format.depth z p) (balanced z p G)
      input.1 input.2.1 G out t ∧ time = setup z p G + t

def Kit.catalog (z : Kit) : Tree.Catalog := ⟨z.task⟩

theorem Kit.det (z : Kit) (tt : Axis T) (ll : Axis I) :
    Task.Deterministic (z.task (K:=K) tt ll) := by
  rintro input u v m n ⟨j,t,rfl⟩ ⟨l,q,rfl⟩
  obtain ⟨rfl,rfl⟩ := t.unique q
  exact ⟨rfl,rfl⟩

theorem Kit.Valid.uniform (a : z.Valid C L) (h : suitable ε z.depth) :
    Uniform z.catalog (constant z.depth C L) ε := by
  refine ⟨positive_constant ..,fun tt ll => z.det tt ll,?_⟩
  intro T I K _ _ _ _ _ _ tt ll A live G n m w alt clean g q v y
  let p := 2*ll.len + tt.len
  have u : p+1 ≤ n := by unfold p;rw [tt.length_eq,ll.length_eq];omega
  have B := operational a.rates p g
  have r := a.last (K:=K) u v g y
  have w₀ := room a.rates p g
  obtain ⟨S,U,i,t,f,e,c⟩ :=
    transport_spec (tt:=tt) (ll:=ll) B r w₀ live alt clean
  have l : i ≤ min G (p+1) := by
    have h₀ := card_le_univ S
    have h₁ := e.gain
    refine le_min e.cap ?_
    unfold p
    rw [tt.length_eq]
    omega
  have b := total (L:=L) (i:=U.card) h a.rates g u v y
    (l.trans w₀.bound)
  refine ⟨S,U,i,⟨setup z p G+t,⟨t,f,rfl⟩,(Nat.add_le_add_left c _).trans b⟩,e⟩

end Format

end
end FastLDMI.Blocking.Tree
