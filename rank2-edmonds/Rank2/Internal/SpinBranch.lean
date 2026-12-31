import Rank2.Internal.SpinRecover

/-! Build the two adjacency matrices needed by the classification
procedure. The displaced one is built on a fixed sampled parameter. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut Surface
open Rank2.Prime (Edge)

variable {m n d h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {r : Directory m} {u v : K} {o : Fin m}
    {c : Fin samples → K} {τ : Fin n → Fin m}

def graphAt (d m : ℕ) : Code (Docket d m) (Edges m) := .seq .fst (Docket.graph d m)

theorem graphAt_ok (hl : Low g h (Docket d m) (Docket.data z a C b)) :
    Cost g (graphAt d m) (Docket.data z a C b)
      (Bag.matrix (Edge (Rect.normal a C b))) (Docket.graphW m) h :=
  (Docket.graph_ok hl.1).pull (Peek.fst ..)

def newer (d : ℕ) (o : Fin m) : Code (Buffer d m) (Edges m) :=
  .seq (.keep (changeF d o lead true)
    (refresh (.seq .fst (letters d m)) (.seq .snd .snd))) (graphAt d m)

def newerW (m : ℕ) := changeW m true + refreshW m + Docket.graphW m

theorem newer_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (r : Directory m) (o : Fin m) :
    Cost g (newer d o) (basis z a C b s r u v,c)
      (Bag.matrix (Edge (finalAt (initial a C b) s u v c lead))) (newerW m) (raisedH h true) := by
  let y := basis z a C b s r u v
  let x : Change m K := (shifts s u v (c lead) true,turn (initial a C b) s u v (c lead) true)
  have hh := change_ok hi hv s r hc.low o lead true
  have hp := Peek.fst (A := Basis d m) (B := Point samples) g y c
  have hz := hp.left.left.left.left.left.left.cost (h := h) hi.low.1.1.1
  have hs := Peek.snd (A := Buffer d m) (B := Change m) g (y,c) x
  have hl := (hz.weaken le_rfl (le_change h true)).pull
    (Peek.fst (A := Buffer d m) (B := Change m) g (y,c) x)
  have he := refresh_ok hl (hs.right.cost (h := changeH h true) hh.low.2) hi.inj
    (hi.bound.trans (le_change h true))
  have hc' := (hh.keep he).seq (graphAt_ok he.low)
  rw [max_eq_right (show changeH h true ≤ cellsH (changeH h true) from le_max_left ..),
    max_self] at hc'
  exact hc'

def edges (d : ℕ) (o : Fin m) : Code (Buffer d m) (MapInput m) :=
  .pair (.seq (.seq (sights d m) .fst) (graphAt d m)) (.pair (newer d o) (original d m))

def edgesW (m : ℕ) := Docket.graphW m + newerW m

theorem edges_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (r : Directory m) (o : Fin m) :
    Cost g (edges d o) (basis z a C b s r u v,c)
      (mapInput (Edge (Rect.normal a C b)) (Edge (finalAt (initial a C b) s u v c lead)) r)
        (edgesW m) (raisedH h true) := by
  have hp := Peek.fst (A := Basis d m) (B := Point samples) g (basis z a C b s r u v) c
  have hh := ((graphAt_ok hi.low).pull hp.left.left.left).pair
    ((newer_ok hi hv hc r o).pair (hp.left.right.cost (low_list g r)))
  rw [Nat.max_zero,max_eq_right (le_raised h true)] at hh
  exact hh

def branch (d : ℕ) (o : Fin m) : Code (Buffer d m) (Branch m) :=
  .seq (edges d o) (classifyAt o)

def branchW (m : ℕ) := edgesW m + classifyW m
def branchH (h : ℕ) := max (raisedH h true) 12

theorem branch_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (hc : Batch g h (initial a C b) s u v c) (hr : Lists r τ)
    (hs : Survey (initial a C b) s u v c τ) (ho : o.val = 0) :
    Yields g (branch d o) (basis z a C b s r u v,c)
      (Organized (Edge (W (initial a C b))) (Edge (finalAt (initial a C b) s u v c lead)) τ)
        (branchW m) (branchH h) :=
  Yields.seq (edges_ok hi hv hc r o) (classify_ok g hr ho hs.original (hs.graph lead)
    hs.seed.path.prime (hs.prime lead) hs.seed.path.injective)

end Rank2.Internal.Sack.Spin

