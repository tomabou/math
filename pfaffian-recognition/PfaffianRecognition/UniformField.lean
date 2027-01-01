import PfaffianRecognition.UniformRules
import PfaffianRecognition.Program

/-!
# Uniform binary operations

The fixed tree includes the implementation of arithmetic in 𝔽₂(t).
The only numerical parameters here are the dimensions of the input, the
grid length and the coefficient capacity. All arithmetic is expanded to
the operations of the closed binary program.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank Scalar Cost

local instance : Height Bit := trivialHeight Bit
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {F : Type} [Field F] [Height F] {R : Dim → Type}

structure Fixed (B : ∀ d, Backend F Bit (R d)) : Prop where
  zero : Uniform (fun d => erase (B d).zero)
  one : Uniform (fun d => erase (B d).one)
  neg : Uniform (fun d => erase ((B d).unary .neg))
  inv : Uniform (fun d => erase ((B d).unary .inv))
  add : Uniform (fun d => erase ((B d).binary .add))
  sub : Uniform (fun d => erase ((B d).binary .sub))
  mul : Uniform (fun d => erase ((B d).binary .mul))
  div : Uniform (fun d => erase ((B d).binary .div))
  test : Uniform (fun d => erase (B d).test)

variable {H N M G : Dim → ℕ}

theorem fixed_backend (h : PBound Dim.size H) :
    Fixed (fun d => backend Bit (H d)) := by
  constructor <;> trace_tree

theorem fixed_prepare (hg : PBound Dim.size G) (h : PBound Dim.size H) :
    Uniform (fun d => erase (native (certPrepare Bit (N d) (M d) (G d) (H d)))) := by
  trace_tree

end Pfaffian.Template
