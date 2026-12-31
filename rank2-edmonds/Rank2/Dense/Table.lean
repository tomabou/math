import Rank2.Dense.Pair
import Rank2.Stack

/-! Process every nonconstant dense coefficient. When a dimension is
empty, a single pair of zero buffers can be shared by all coefficients. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]

variable [DecidableEq K] {g : Gauge K} {a : Buffers n p m K}

abbrev Bundle (n p m : ℕ) := Table (Fin m) (Panels n p)

/-- All scalar entries are covered, including the unrestricted constant block. -/
def Low (g : Gauge K) (b : ℕ) (a : Buffers n p m K) :=
  ∀ i, Small g b (Matrix.of (a i))

def Proper (g : Gauge K) (h : ℕ) (a : Buffers n p m K) (z : Bundle n p m K) :=
  ∀ i : Fin m, Pieces g h (Matrix.of (a i.succ)) (z i)

def blank (n p m : ℕ) : Code (Buffers n p m) (Panels n p) :=
  .pair (matrix fun _ _ => .lit false) (matrix fun _ _ => .lit false)

def share (n p m : ℕ) : Code (Buffers n p m) (Bundle n p m) :=
  .seq (blank n p m) (.tab fun _ => .arg)

def each (n p : ℕ) (k : Fin m) : Code (Buffers n p m) (Panels n p) :=
  .seq (.atIdx .arg k.succ) (splitBlock n p)

def collect (n p m : ℕ) : Code (Buffers n p m) (Bundle n p m) :=
  if n = 0 ∨ p = 0 then share n p m else .tab (each n p)

def collectW (n p m : ℕ) := 227*(m*n*p) + 8*n + 6*p + 4 + 2*m

theorem share_ok (a : Buffers n p m K) (g : Gauge K) (b : ℕ) (h : n = 0 ∨ p = 0) :
    ∃ z : Bundle n p m K, Meets ((share n p m).run (height g) a) z
      (collectW n p m) (ceiling b) ∧ Proper g (ceiling b) a z := by
  let z : Panels n p K := ((0 : Block n 2 K),(0 : Block 2 p K))
  have u : Reads g (matrix fun _ _ => .lit false) a (0 : Block n 2 K)
      (matCost (Fintype.card (Fin n)) (Fintype.card (Fin 2)) 1) 2 :=
    matrix_meets fun _ _ => ⟨rfl,le_rfl,height_zero g⟩
  have v : Reads g (matrix fun _ _ => .lit false) a (0 : Block 2 p K)
      (matCost (Fintype.card (Fin 2)) (Fintype.card (Fin p)) 1) 2 :=
    matrix_meets fun _ _ => ⟨rfl,le_rfl,height_zero g⟩
  have hz : Meets ((blank n p m).run (height g) a) z
      (matCost n 2 1 + matCost 2 p 1) 2 := by
    simpa only [blank,Fintype.card_fin,max_self] using pair_meets u v
  have hr : Meets ((.tab fun _ : Fin m => .arg : Code (Panels n p) _).run
      (height g) z) (fun _ => z) (Fintype.card (Fin m) * (0+2)) 0 :=
    Code.tab_meets fun _ => ⟨rfl,le_rfl,le_rfl⟩
  have h₀ : height g 0 ≤ ceiling b := (height_zero g).trans (by unfold ceiling;omega)
  refine ⟨fun _ => z,(seq_meets hz hr).weaken ?_ (by unfold ceiling;omega),fun k =>
    ⟨?_,fun _ _ => h₀,fun _ _ => h₀⟩⟩
  · rw [Fintype.card_fin]
    unfold collectW matCost
    omega
  · apply Matrix.ext
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    omega

theorem each_ok (ha : Low g b a) (hp : Promise 2 a) (i : Fin m) :
    ∃ z : Panels n p K, Meets ((each n p i).run (height g) a) z (2+blockW n p) (ceiling b) ∧
      Pieces g (ceiling b) (Matrix.of (a i.succ)) z := by
  obtain ⟨z,hw,hz⟩ := splitBlock_ok (ha i.succ) (hp i)
  have hr : Meets ((.atIdx .arg i.succ : Code (Buffers n p m) _).run (height g) a)
      (a i.succ) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨z,(seq_meets hr hw).weaken le_rfl (Nat.zero_max _).le,hz⟩

theorem collect_ok (ha : Low g b a) (hp : Promise 2 a) :
    ∃ z : Bundle n p m K, Meets ((collect n p m).run (height g) a) z
      (collectW n p m) (ceiling b) ∧ Proper g (ceiling b) a z := by
  unfold collect
  split
  · exact share_ok a g b (by assumption)
  next hh =>
    choose z hz hr using each_ok ha hp
    have hb := Nat.mul_le_mul_left m (blockW_bound (n := n) (p := p) (by omega) (by omega))
    rw [Nat.mul_left_comm m 227,← Nat.mul_assoc m n p] at hb
    refine ⟨z,(Code.tab_meets hz).weaken ?_ le_rfl,hr⟩
    rw [Fintype.card_fin,show 2+blockW n p+2 = blockW n p + 4 by omega]
    unfold collectW
    omega

end Rank2.Audit.Dense
