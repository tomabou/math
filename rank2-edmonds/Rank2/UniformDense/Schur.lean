import Rank2.UniformDense.Strip

/-! Reuse the first strip when scanning for the second pivot and
forming its strip. No full-size Schur complement is allocated. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {a a' : Reader K n p} {A : Block n p K} {h h' : K → ℕ}

/-- Two strip handles, two indexed loads, a multiply, a matrix
lookup and a subtraction. -/
def reduced (h : K → ℕ) (a : Reader K n p) (s : Strip K n p)
    (i : Fin n) (j : Fin p) : Run K :=
  tick 2 <| binary h .sub (a i j)
    (binary h .mul (load h s.col i) (load h s.row j))

def stage (b : ℕ) := 4*b+13

theorem Reads.reduced_ok (ha : Reads g a A w b) {s : Strip K n p} {d : Corner n p}
    (hs : CorrectStrip g b A d s) :
    Reads g (reduced (height g) a s) (rest A d) (w+32) (stage b) := by
  have ht (i : Fin n) (j : Fin p) :
      Post (reduced (height g) a s i j) (w+32) (stage b) (fun y => y = rest A d i j) ∧
        height g (rest A d i j) ≤ stage b := by
    have hc := hs.col i
    have hr := hs.row j
    have hp := Forest.height_mul hc.2 hr.2
    have hb := height_sub (ha.low i j) hp
    have hm := binary_ok (g:=g) (load_ok s.col i hc.1 hc.2) (load_ok s.row j hr.1 hr.2)
      .mul
    have hv := (binary_ok (g:=g) (ha.entry i j) hm .sub).tick 2
    simp only [Binary.eval] at hv
    have h₀ := ha.low i j
    have h₁ := hc.2
    have h₂ := hr.2
    exact ⟨hv.mono (by omega) (by unfold stage;omega),hb.trans (by unfold stage;omega)⟩
  exact ⟨fun i j => (ht i j).1,fun i j => (ht i j).2⟩

theorem reduced_same (ha : ∀ i j, Same (a i j) (a' i j)) (s : Strip K n p) (i : Fin n)
    (j : Fin p) : Same (reduced h a s i j) (reduced h' a' s i j) := by
  have hl : Same (load h s.col i) (load h' s.col i) := ⟨rfl,rfl⟩
  have hr : Same (load h s.row j) (load h' s.row j) := ⟨rfl,rfl⟩
  exact (binary_same (ha i j) (binary_same hl hr .mul) .sub).tick 2

end Rank2.UniformDense
