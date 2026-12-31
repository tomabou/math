import Rank2.RightBasis.Cursor
import Rank2.Assembly.Measure
import Rank2.UniformMM.Arrays

/-! Assemble the rank-test table from the original input each time.
The only retained state between different rank tests is a list of indices. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Pencil Run UniformMM
variable {n p m b : ℕ} {K : Type} [Field K] {g : Gauge K} {a : Data n p m K}

def product (h : K → ℕ) (a : Data n p m K) (i : Fin m) (z : Cell n p)
    (j : Fin 2) : Run K :=
  (Run.step (a.2.1 i z.1 j) 6).bind fun x =>
  (Run.step (a.2.2 i j z.2) 6).bind fun y =>
    Run.step (x*y) 1 (h (x*y))

def coefficient (h : K → ℕ) (a : Data n p m K) (i : Fin m) (z : Cell n p) : Run K :=
  (product h a i z 0).bind fun x =>
  (product h a i z 1).bind fun y =>
    Run.step (x+y) 1 (h (x+y))

def construct (h : K → ℕ) (a : Data n p m K) (u : Book m) :
    Run (Array2 K u.count (n*p)) :=
  collect fun j =>
    (Run.step (u.pick j) 4).bind fun i => cells (coefficient h a i)

def fieldCost (n p k : ℕ) := 2+k*(16+n*p*37)
def fieldPeak (b : ℕ) := 4*b+7

theorem coefficient_ok (ha : InputBound g b a) (i : Fin m) (z : Cell n p) :
    Meets (coefficient (height g) a i z) (col a i z) 27 (fieldPeak b) ∧
      height g (col a i z) ≤ fieldPeak b := by
  have ht (j : Fin 2) : height g (a.2.1 i z.1 j * a.2.2 i j z.2) ≤ b+b+2 :=
    Assembly.height_mul (ha.2.1 z.1 (i,j)) (ha.2.2 (i,j) z.2)
  have hs := height_add (ht 0) (ht 1)
  simp only [col,entry,Fin.sum_univ_two,coefficient,product,Run.bind,Run.step,Meets,fieldPeak]
  have := ht 0
  have := ht 1
  exact ⟨⟨True.intro,by omega,by omega⟩,by omega⟩

theorem construct_ok (ha : InputBound g b a) (u : Book m) :
    let r := construct (height g) a u
    graph r.val = flat a u ∧ r.work ≤ fieldCost n p u.count ∧
    r.peak ≤ fieldPeak b ∧ Small g (fieldPeak b) (flat a u) := by
  let v := fun j => Vector.ofFn (col a (u.pick j) ∘ finProdFinEquiv.symm)
  have hs (j : Fin u.count) : Meets (Run.step (u.pick j) 4) (u.pick j) 4 (fieldPeak b) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have h : Meets (construct (height g) a u) (Vector.ofFn v) (fieldCost n p u.count)
      (fieldPeak b) := by
    unfold construct fieldCost
    have hw (j : Fin u.count) : Meets
        ((Run.step (u.pick j) 4).bind fun i => cells (coefficient (height g) a i))
        (v j) (11+n*p*37) (fieldPeak b) :=
      ((hs j).bind (cells_ok fun z => (coefficient_ok ha (u.pick j) z).1)).weaken
        (by omega) (max_le le_rfl le_rfl)
    exact (collected hw).weaken (by rw [show 11+n*p*37+5 = 16+n*p*37 by omega]) le_rfl
  refine ⟨?_,h.2.1,h.2.2,fun i j => (coefficient_ok ha (u.pick i) (finProdFinEquiv.symm j)).2⟩
  rw [h.1]
  ext i j : 1
  simp only [graph,Matrix.of_apply,v,ofFn_at]
  rfl

end Rank2.RightBasis
