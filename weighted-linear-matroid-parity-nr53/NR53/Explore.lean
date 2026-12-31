import NR53.ReelFold
import NR53.PaidWhile
import UMP.WallPlanThin

/-! Direct addresses for the graph traversal. An outgoing list records only the two endpoints of each edge. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Topology
open Finset Reel UMP.Shell UMP.Shell.TreeBasis UMP.Shell.TreeBasis.Planner
variable {X F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

abbrev Arc := ℕ × ℕ
abbrev Arcs := Data Arc
abbrev Index := ℕ × Mem Arcs
abbrev Color := Mem Bool × Arcs
abbrev Stack := Index × Arcs × Color

def edge {Y : Type} (e : Y → ℕ) (p : Y × Y) : Arc := (e p.1,e p.2)
def edges {Y : Type} (e : Y → ℕ) := Reel.image (0,0) (edge e)
def clear : Arc := (0,0)

structure Scene where
  W : Type
  R : Type
  [eq : DecidableEq W]
  addr : W → ℕ
  inj : Function.Injective addr
  ps : List (Pick W R)

attribute [instance] Scene.eq

namespace Scene
variable (g : Scene)

abbrev Point (g : Scene) := Pick g.W g.R
abbrev StateAt (g : Scene) := State g.W g.R

def pair (p : g.Point) : Arc := (g.addr p.src,g.addr p.dst)
def raw (l : List g.Point) := Reel.image clear g.pair l
def index : Index := (g.ps.length,group clear g.pair Prod.fst g.ps)
def bits (q : Finset g.W) (i : ℕ) := decide (i ∈ q.image g.addr)
def color (s : g.StateAt) : Color := (g.bits (seen s),edges g.addr (s.es.map Prod.swap))
def form (l : List g.Point) (s : g.StateAt) : Stack := (g.index,g.raw l,g.color s)

theorem read (x : g.W) : g.index.2 (g.addr x) = g.raw (outgoing g.ps x) := by
  simp [index,group,raw,outgoing,pair,g.inj.eq_iff]

theorem test (q : Finset g.W) (x : g.W) :
    g.bits q (g.addr x) = true ↔ x ∈ q := by
  simp [bits,g.inj.eq_iff]

theorem write (q : Finset g.W) (x : g.W) :
    g.bits (insert x q) = store (g.bits q) (g.addr x) true := by
  funext y
  by_cases e : y = g.addr x
  · simp [e,bits]
  · rw [store_other _ _ e];simp [bits,e]

theorem visit_seen (s : g.StateAt) (p : g.Point) :
    seen (visit s p) = insert p.dst (seen s) := by
  ext; simp [visit,seen]

theorem root_seen (s : g.StateAt) (p : g.W) :
    seen (root s p) = insert p (seen s) := by
  ext; simp [root,seen]

theorem new_color (s : g.StateAt) (p : g.Point) :
    g.color (visit s p) =
      (store (g.color s).1 (g.addr p.dst) true,push (g.pair p).swap (g.color s).2) := by
  rw [color,g.visit_seen,g.write]
  simp only [visit,List.map_cons,edges,image_cons]
  rfl

theorem root_color (s : g.StateAt) (p : g.W) :
    g.color (root s p) = (store (g.color s).1 (g.addr p) true,(g.color s).2) := by
  rw [color,g.root_seen,g.write];rfl
end Scene

end NR53.Topology
