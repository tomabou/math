import FastLDMI.Global.Finder.Local
import FastLDMI.Global.Finder.Project

/-! # Unexpanded families of ordered rays in original coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


variable {u : Record V K} {d : Finset V} {E : Matrix V V K}

theorem Free.ne (m : Free E d) {i : V} (h : i ∈ d) : E i ≠ 0 := by
  intro b
  obtain ⟨r,a⟩ := m (fun _ => 1)
  have y := a i h
  rw [b,zero_dotProduct] at y
  exact zero_ne_one y

theorem Free.one (m : Free E d) {i : V} (h : i ∈ d) :
    ∃ r : V → K, r ⬝ᵥ E i ≠ 0 ∧ ∀ j ∈ d, j ≠ i → r ⬝ᵥ E j = 0 := by
  obtain ⟨r,a⟩ := m (Star.unitVec K i)
  refine ⟨r,?_,fun j e n => ?_⟩
  · rw [dotProduct_comm,a _ h,Star.delta,if_pos rfl]; exact one_ne_zero
  rw [dotProduct_comm,a _ e,Star.delta,if_neg (Ne.symm n)]

def rayPoint (k : V) (z : V → K) (n : z ≠ 0) : Arms.Point k K :=
  let y := ray_exists k n
  ⟨y.choose,z,y.choose_spec.1,y.choose_spec.2⟩

/-- A board in physical coordinates includes its blank label. The other
members of the board give rows for independent nonempty responses. -/
structure Board (k : V) (u : Record V K) : Prop where
  center : k ∈ u.indices
  zero : ∀ i ∈ u.indices, u.height i = 0 ↔ i = k
  packed : ∀ i ∈ u.indices, ∀ v < u.height i, ∃ j ∈ u.indices, u.height j = v
  free : Free u.vector u.indices
  hub : ∀ i ∈ u.indices, i ≠ k → u.vector i k = 0
  unit : u.vector k = Star.unitVec K k
  empty : ∀ i ∈ u.indices, u.pick i = ∅ ↔ i = k

namespace Board
variable (p : Board k u)

def flag (p : Board k u) : Flag V (Arms.Point k K) u.indices where
  arm i := rayPoint k (u.vector i) (p.free.ne i.property)
  level i := u.height i
  support i := u.pick i

def exact (p : Board k u) (S : Table V K) (W : Finset V → Prop) :=
  p.flag.Exact Arms.Point.reads (proposal k S W)

def ordered (u : Record V K) := Set.InjOn u.height ↑u.indices

def blank (p : Board k u) : u.indices := ⟨k,p.center⟩

theorem blank_eq : p.flag.support p.blank = ∅ := (p.empty _ p.center).mpr rfl

theorem blank_vec : (p.flag.arm p.blank).vec = Star.unitVec K k := p.unit

theorem nonempty (i : u.indices) (y : p.flag.support i = ∅) : p.flag.level i = 0 :=
  (p.zero _ i.property).mpr ((p.empty _ i.property).mp y)

theorem separates (i : u.indices) :
    ∃ r, (p.flag.arm i).reads r ∧ ¬p.flag.higher Arms.Point.reads i r := by
  obtain ⟨r,y,e⟩ := p.free.one i.property
  refine ⟨r,y,?_⟩
  rintro ⟨j,t,m⟩
  exact m (e j j.property (fun b => p.flag.improves_irrefl i ((Subtype.ext b) ▸ t)))

end Board

end
end FastLDMI.Global.Finder
