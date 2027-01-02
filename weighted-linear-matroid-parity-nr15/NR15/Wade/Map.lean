import NR15.Wade.Projected

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wade

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}
  {u v : Fin n → Fin n → F} {u' v' : Fin m → Fin m → F}
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}

namespace Match
variable {σ : Fin n → Fin m}
variable (c : Match e x y a b j)
local notation "C" => Level.cell y b j
local notation "O" => e '' (Level.cell y b j)
include c

theorem moved (m : (e j,a) ∈ nodes n x) : (j,b) ∈ nodes _ y := by
  refine mem_nodes.mpr ⟨c.deep _ c.owner,?_⟩
  have t : Packing.IndexStack.wide (e j) (Level.cell x a (e j)) := (mem_nodes.mp m).2
  rw [c.left] at t
  obtain ⟨i,k,⟨l,w,rfl⟩,⟨t,g,rfl⟩,ne,v,u⟩ := t
  exact ⟨l,t,w,g,fun y => ne (congrArg e y),fun y => v (congrArg e y),fun y => u (congrArg e y)⟩

theorem member (i : Fin n) : i ∈ region x (e j,a) ↔ ∃ k ∈ C, e k = i := by
  simp only [region,Set.mem_toFinset,c.left,Set.mem_image]

theorem to_node (m : (e j,a) ∈ nodes n x)
    (h : Twig.Archive x r A) (h' : Twig.Archive y s B)
    (z : ∀ i, σ (e i) = i)
    (x₀ : Sealed x A N a (e j) O D v) (y₀ : Arbor y B b j C E v')
    (g : ∀ i ∈ C, ∀ j ∈ C, N (e i) (e j) = B i j) :
    Corresponds x y σ (e j,a) (j,b) := by
  refine ⟨c.moved m,?_,?_,?_,?_,?_,?_⟩
  · ext i
    rw [mem_image]
    constructor
    · rintro ⟨k,u,rfl⟩
      obtain ⟨w,l,rfl⟩ := (c.member _).mp u
      rw [z];exact Set.mem_toFinset.mpr l
    intro t
    exact ⟨e i,(c.member _).mpr ⟨_,Set.mem_toFinset.mp t,rfl⟩,z i⟩
  · intro i w
    obtain ⟨k,t,rfl⟩ := (c.member _).mp w
    rw [z,h'.extent,h.extent]
    exact c.sizes t
  · intro i w r q
    obtain ⟨k,t,rfl⟩ := (c.member _).mp w
    obtain ⟨l,y,v⟩ := c.next t
    have w : r = e l := Fin.ext (q.symm.trans y)
    rw [w,z,z]
    exact v
  · intro i w
    obtain ⟨k,t,rfl⟩ := (c.member _).mp w
    rw [z];exact c.price k t
  · intro i w _
    obtain ⟨k,t,rfl⟩ := (c.member _).mp w
    rw [z];exact c.trial t
  intro i w i' w' l
  obtain ⟨k,t,rfl⟩ := (c.member _).mp w
  obtain ⟨k',t',rfl⟩ := (c.member _).mp w'
  rw [z,z]
  exact c.project x₀ y₀ g t t' l

end Match

end NR15.Wade
