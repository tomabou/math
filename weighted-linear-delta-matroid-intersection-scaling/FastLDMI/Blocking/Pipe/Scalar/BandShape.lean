import FastLDMI.Blocking.Pipe.Scalar.Curve7

/-! Integral grids for the two rectangular products. runtime dimensions use powers of an integer only. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve

variable {K : Type} [Field K] [DecidableEq K] {r j m n p k : ℕ}

structure Shape where
  granularity : ℕ
  positive : 0 < granularity
  level : ℕ
  ok : level ≤ 3 * granularity

namespace Shape
variable (g : Shape)

def full := 12*g.granularity
def half := 6*g.granularity
def hits := 4*g.level
def room := 2*g.level
def depth := min g.room (3*g.granularity-g.level)
def slab := g.full - g.depth
def scan := g.full - g.hits
def batch := g.scan - g.depth
def pull := g.batch - g.depth
def columnPrice := g.full + g.pull + g.room
def checkPrice := 2*g.full - 6*g.level - g.depth
def target := 2*g.full + g.room

theorem dimensions :
    g.hits ≤ g.full ∧ g.depth ≤ g.full ∧ g.depth ≤ g.scan ∧ g.depth ≤ g.batch ∧
    g.depth ≤ g.room ∧ 2*g.half = g.full ∧ 2*g.room = g.hits := by
  have := g.ok
  unfold batch scan depth hits room full half
  omega

theorem cancel :
    g.slab+g.depth=g.full ∧ g.scan+g.hits=g.full ∧ g.batch+g.depth=g.scan ∧
    g.pull+g.depth=g.batch ∧ g.pull+g.hits+2*g.depth=g.full ∧
    g.columnPrice+g.hits+2*g.depth = g.target ∧ g.checkPrice+2*g.hits+g.depth=g.target := by
  have := g.ok
  unfold checkPrice target columnPrice pull batch slab scan depth hits room full
  omega

private theorem twoTrim (a b c : ℝ) : a-b-c-c = a-b-2*c := by ring

theorem dp6 : Rectangle.U g.full g.pull g.half ≤ (g.columnPrice : ℝ) := by
  obtain ⟨a,_,b,c,_⟩ := g.dimensions
  rw [columnPrice,Nat.cast_add,Nat.cast_add,pull,Nat.cast_sub c,batch,Nat.cast_sub b,
    scan,Nat.cast_sub a,depth,Nat.cast_min,Nat.cast_sub g.ok]
  unfold room hits full half
  push_cast
  rw [twoTrim]
  exact dp6_real (by exact_mod_cast g.positive : 0 < (g.granularity : ℝ))
      (Nat.cast_nonneg g.level) (by exact_mod_cast g.ok)

theorem dp7 : Rectangle.U g.scan g.batch g.half ≤ (g.checkPrice : ℝ) := by
  obtain ⟨a,_,b,_⟩ := g.dimensions
  have h : 6*g.level ≤ 2*g.full := by have := g.ok;unfold full;omega
  have k : g.depth ≤ 2*g.full-6*g.level := by have := g.ok;unfold depth room full;omega
  rw [checkPrice,Nat.cast_sub k,Nat.cast_sub h,batch,Nat.cast_sub b,scan,Nat.cast_sub a,
    depth,Nat.cast_min,Nat.cast_sub g.ok]
  unfold room hits full half
  push_cast
  rw [show 2*(12*(g.granularity:ℝ))=24*g.granularity by ring]
  exact dp7_real (by exact_mod_cast g.positive) (Nat.cast_nonneg g.level)
      (by exact_mod_cast g.ok)

end Shape

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
