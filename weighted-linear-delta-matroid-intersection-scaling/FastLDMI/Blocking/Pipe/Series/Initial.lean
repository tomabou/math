import FastLDMI.Blocking.Pipe.Series.Admissions

/-! The empty reachable frame has no outstanding invoice. All physical arrays, including initially empty masks, are explicitly initialized. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

def beginState (K : Type) [Zero K] (S : SetOf d) : Result (State d K) :=
  let m := Wall.blank K d.capacity d.levels
  let z := Screen.emptyPages d.side d.levels d.successes
  let a := subtract S S
  let b := tabulate (Bound.given d.capacity) (fun i => Result.mk i pass1)
  ⟨⟨m.value,z.value,a.value,b.value⟩,fields 4+callWith 2+m.cost+callWith 3+z.cost+
    callWith 2+a.cost+callWith 1+b.cost+produce 4⟩

def beginning (K : Type) [Zero K] (S F : SetOf d) : Context d K :=
  ⟨⟨0,S,S,id⟩,S,F⟩

theorem reserve_zero (S F : SetOf d) : (beginning K S F).frame.reserve = 0 := by
  simp [beginning,Memo.Frame.reserve,Memo.Frame.rows,Memo.balance]

theorem beginning_ready (h : Curve.Balanced d) (S F : SetOf d) :
    Ready (beginState K S).value h (beginning K S F) := by
  have y : Guide (0 : Table d.capacity K) S S := by
    refine ⟨fun _ _ _ => rfl,Subset.rfl,?_,?_⟩ <;> simp
  simp only [beginState,Screen.emptyPages_eq,subtract_eq,
    MM.tabulate_uniform (Bound.given d.capacity) (fun i => i)]
  refine ⟨rfl,rfl,⟨y,.init y⟩,⟨Subset.rfl,Subset.rfl,?_,?_⟩,.inl rfl,
    Wall.blank_height _ _ _ _,?_,?_⟩ <;> simp [Correct,Cold,beginning]

theorem beginning_funds (h : Curve.Balanced d) (S : SetOf d) :
    Screen.total t d.successes (beginState K S).value.pages ≤
    Screen.allowance t d.successes d.side * d.capacity := by
  simp only [beginState,Screen.emptyPages_eq]
  exact Screen.blank_mass (standard h)

theorem beginning_capital (S : SetOf d) :
    Wall.capital C d.capacity d.globalRank (beginState K S).value.cache = 0 :=
  Wall.blank_capital _ _ _ _ _

end Archive

end
end FastLDMI.Blocking.Tree
