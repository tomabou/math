import Rank2.Merge.Minor
import Rank2.Auto.Polynomial
import Rank2.Auto.Emit
import Rank2.Online.Descend

/-! Constant-order determinant circuits. A template has no instance or
dimension parameter except the fixed coefficient rank (two in the final
algorithm). The permutation loops construct its scalar expression once. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Internal Merge
variable {I : Type} {A : Wire} {c : ℕ}

@[macro_inline] def sumP {f : I → PowerF A} (e : ∀ i, EP (f i)) :
    ∀ l, EP (Formula.sumP f l) :=
  descendList (P:=fun l => EP (Formula.sumP f l))
    (fun _ => by rw [Formula.sumP];emit_ep)
    (fun i _ ih => by rw [Formula.sumP];exact (e i).add (ih ()))

@[macro_inline] def prodP {f : I → PowerF A} (e : ∀ i, EP (f i)) :
    ∀ l, EP (Formula.prodP f l) :=
  descendList (P:=fun l => EP (Formula.prodP f l))
    (fun _ => by rw [Formula.prodP];emit_ep)
    (fun i _ ih => by rw [Formula.prodP];exact (e i).mul (ih ()))

def signed [Fintype I] [DecidableEq I] (σ : Equiv.Perm I) :
    EP (Formula.signed (A:=A) σ) := by
  unfold Formula.signed
  split <;> emit_ep

def border (i j : Block 1 c ⊕ Unit) : EP (Test.border i j) := by
  cases i <;> cases j <;> rw [Test.border] <;> emit_ep

def det (c : ℕ) : EP (Formula.detP (Test.border (c:=c))) := by
  unfold Formula.detP
  exact sumP (fun σ => (signed σ).mul (prodP (fun i => border (σ i) i) _)) _

structure Template (c : ℕ) where
  read : EC (Test.coefficients c) 256 8

def generate (c : ℕ) : Template c := ⟨(det c).vector (Test.size c) le_rfl⟩

def rankTwo : Template 2 := generate 2

end Rank2.OnlineMerge
