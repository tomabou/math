import PfaffianRecognition.UniformOps

/-!
# One binary instruction tree for the construction program

The constructor and all its subroutines have the same instruction tree
at every dimension, up to natural parameters supplied by fixed header
programs. These parameters include all array bounds and loop counts.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank WS
open scoped Classical
local instance : Height Bit := trivialHeight Bit

variable {F : Type} [Field F] [Height F] {R : Dim → Type}
  {B : ∀ i, Backend F Bit (R i)}
  {m g : Dim → ℕ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Algorithm Cost Scalar

variable {n : Dim → ℕ}

theorem fixed_center (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    (t : Plan) (H : Dim → ℕ) :
    Uniform fun i => tree (B i) (certCenter (n := n i) (m := m i) (g := g i) t (H i)) := by
  have a := fixed_iterate s hn hm hg t.base t.first (fun _ => 0) H
  have b := fixed_saturate s hm hg t.system t.last
    (fun i => coreHeight (n i) (n i) 0 (evalHeight (m i) 0 (baseHeight t (n i) (m i) (H i)))) H
  have hc := card_fin hn
  cases s
  trace_tree

theorem fixed_search (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    (L : ℕ) (H Z : Dim → ℕ) :
    Uniform fun i => tree (B i) (certSearch (n := n i) (m := m i) (g := g i) L (H i) (Z i)) := by
  have a := fixed_test s hn hm (fun i => Z i+H i+1)
  unfold certSearch
  apply find_fixed s hm hg <;> cases s <;> trace_tree

theorem fixed_reduce (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    (L : ℕ) (H Z : Dim → ℕ) :
    Uniform fun i => tree (B i) (certReduce (n := n i) (m := m i) (g := g i) L (H i) (Z i)) := by
  have a := fixed_search s hn hm hg L H Z
  have h1 := fixed_test s hn hm (fun i => Z i+H i+1)
  have h2 := fixed_test s hn hm (fun _ => 0)
  cases s
  trace_tree

theorem fixed_answer (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (hg : PBound Dim.size g) (t : Plan) (H : Dim → ℕ) :
    Uniform fun i => tree (B i) (Cost.certAnswer (n := n i) (m := m i) (g := g i) t (H i)) := by
  have a := fixed_center s hn hm hg t H
  have b := fixed_reduce s hn hm hg t.last H
    (fun i => centerHeight t (n i) (m i) (H i))
  trace_tree

theorem fixed_program (t : Plan) :
    Uniform fun i => erase (program t Bit i.r i.n) := by
  have hn := PBound.rows
  have hm := PBound.vars
  have hg := poly_width t hm
  have hh := (poly_answer t hn hm hg hg).add hg
  have a := fixed_prepare (N := Dim.r) (M := Dim.n) hg hh
  have b := fixed_answer (fixed_backend hh) hn hm hg t (fun i => width t i.n)
  exact Uniform.pair (.tag _) (.pair a b)

end Pfaffian.Template
