import FastLDMI.TS2.Stitch.Compile
import FastLDMI.Global.Spiral.Templates

/-! # One weighted search template for every dimension and field -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Concrete
open Finder
noncomputable section

set_option synthInstance.maxSize 2200

open TS2

def Weighted (p : Plant.Code) (v : p.Valid) (x : Tied.Compiler) : Prop :=
  ∃ r : MM.Kernels, x = Stitch.compiler p v (Rates.family r)

theorem weighted (p : Plant.Code) (v : p.Valid) :
    Tied.Supplies (Weighted p v) := by
  intro ε h g a _
  obtain ⟨r,b,d,e,f,y⟩ := MM.matrix_kernels (show 0 < ε/2 by positivity)
  let q : Global.Arithmetic (ε/2) := ⟨r,b,d,e,f,y⟩
  refine ⟨Stitch.compiler p v (Rates.family q.kernels),⟨q.kernels,rfl⟩,
    fun n => Rates.total n (Rates.Growth.allowance q g n),?_,?_⟩
  · exact (Rates.Growth.billing (Rates.Growth.allowance_ok q a)).extend (by linarith)
  intro V K _ _ _ _ ι N H c s k m u i j x
  exact Stitch.verified v ((Rates.Growth.account q g s).valid K c (x.trans k)) u j s V ι x k

end
end FastLDMI.Global.Concrete
