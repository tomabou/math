import PfaffianRecognition.UniformRank

/-!
# Uniform computation of the marked determinants
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank WS
open scoped Classical
local instance : Height Bit := trivialHeight Bit

variable {F : Type} [Field F] [Height F] {R : Dim → Type}
  {B : ∀ i, Backend F Bit (R i)}
  {m : Dim → ℕ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Algorithm Cost Scalar
variable {n : Dim → ℕ}

theorem fixed_det (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (Z : Dim → ℕ) :
    Uniform fun i => tree (B i) (certDet (n := n i) (m := m i) (Z i)) := by
  have hc := card_fin hn
  cases s
  trace_tree

theorem fixed_test (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (Z : Dim → ℕ) :
    Uniform fun i => tree (B i) (certTest (n := n i) (m := m i) (Z i)) := by
  have a := fixed_det s hn hm Z
  cases s
  trace_tree

end Pfaffian.Template
