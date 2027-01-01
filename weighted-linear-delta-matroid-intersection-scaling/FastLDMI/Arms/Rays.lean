import FastLDMI.Arms.Realization
import FastLDMI.Forest.View

/-! # Child tests in the physical price-table model

Every local output carries a plane and a nonzero representative of its
projective response. These are semantic witnesses. All probes on this
type are scalar dot products on the physical coordinates.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Arms
open Polar Polar.Bundle

variable {V G K : Type} [Fintype V] [DecidableEq V] [Field K]

structure Point (h : V) (K : Type) [Field K] where
  plane : Rep V K
  vec : V → K
  valid : Plane plane
  ray : Ray h vec plane

namespace Point
variable {h : V}

def reads (p : Point h K) (r : V → K) := r ⬝ᵥ p.vec ≠ 0

theorem eq_read (p : Point h K) (r : V → K) :
    Tests p.plane h r ↔ p.reads r := p.ray.tests

theorem read_equiv (p q : Point h K) (e : Same p.plane q.plane) (r : V → K) :
    p.reads r ↔ q.reads r :=
  (p.ray.same e).tests.symm.trans q.ray.tests

end Point

variable [DecidableEq G] {g : V → G} {h : Heads g}

abbrev Ports (h : Heads g) (K : Type) [Field K] (i : G) := Point (h i) K

def tests (h : Heads g) (K : Type) [Field K] (i : G)
    (p : Ports h K i) (r : Part g i → K) := p.reads r

def product (p : ∀ i, Ports h K i) := direct g (fun i => (p i).plane)

def accepts (h : Heads g) (C : Change V K) (p : ∀ i, Ports h K i) :=
  Shows (C * product p) ∅

variable [Fintype G]

theorem accepts_context {C : Change V K} (iso : Iso C) (h : Heads g) :
    Context (tests h K) (accepts h C) := by
  let E := C⁻¹ * graph univ 0
  have planeE : Plane E := iso.inv.map (coord_plane _)
  have equiv (p : ∀ i, Ports h K i) : accepts h C p ↔ Apart (product p) E := by
    have valid : Plane (product p) := plane (fun i => (p i).valid)
    rw [accepts,← apart_horizontal _ (iso.map valid),iso.pull]
  intro p ok i
  obtain ⟨r,_,_,a⟩ := detect planeE (fun j => (p j).valid) ((equiv p).mp ok) (p i).ray
  refine ⟨r,fun q same => (equiv q).trans ?_⟩
  have eq : ∀ j, j ≠ i → (p j).plane = (q j).plane :=
    fun j n => congrArg Point.plane (same j n)
  exact (a (fun j => (q j).plane) _ (q i).valid (q i).ray eq).trans (q i).ray.tests

end FastLDMI.Arms
