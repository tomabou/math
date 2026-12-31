import Rank2.Merge.End
import Rank2.ShiftTables

/-! Recenter all data of a chart after a regular simultaneous change.
The height invariant is stated for every legal partial completion, so
recursion does not iterate the height bound for matrix inversion. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}

def recenter (a : Chart s c u r K) (y : Fin s → K) : Chart s c u r K :=
  let C := Matrix.of a.1.2
  let S := res C (delta c a.1.1 y)
  ((y, advance C S),entries a y,moveL C S (Matrix.of a.2.2.1),
    moveR C S (Matrix.of a.2.2.2))

def Allowed (z : Fin d → K) (x y : Fin s → K) :=
  ∀ i, y i = x i ∨ y i ∈ Set.range z

def Ready (g : Gauge K) (h : ℕ) (z : Fin d → K) (a : Chart s c u r K) :=
  Nonzero a.2.1 ∧ ∀ y, Allowed z a.1.1 y → Legal a.1 y →
    Low g h (Chart s c u r) (recenter a y)

theorem delta_add (x y w : Fin s → K) :
    delta c x y + delta c y w = delta c x w := by
  unfold delta
  rw [diagonal_add]
  congr 1
  funext i
  abel

theorem legal_self (a : Base s c K) : Legal a a.1 := by simp [Legal,regular,delta_self]

theorem recenter_self (a : Chart s c u r K) : recenter a a.1.1 = a := by
  have he : entries a a.1.1 = a.2.1 := by
    funext j
    simp [entries,Transfer.res,delta_self]
  simp only [recenter,he,Transfer.res,delta_self,advance,moveL,moveR,Matrix.zero_mul,
    Matrix.mul_zero,add_zero]
  rfl

theorem Ready.low (ha : Ready g h z a) : Low g h (Chart s c u r) a := by
  have hw := ha.2 _ (fun _ => .inl rfl) (legal_self _)
  rwa [recenter_self] at hw

theorem Ready.good (ha : Ready g h z a) : Good g h a :=
  ⟨ha.low.1,ha.low.2.1,ha.low.2.2.1,ha.low.2.2.2,ha.1⟩

theorem recenter_legal (hx : Legal a.1 x) (hy : Legal (recenter a x).1 y) :
    Legal a.1 y := by
  have he := (of_regular hx).compose (of_regular hy)
  rw [show (recenter a x).1.1 = x from rfl,delta_add] at he
  exact he.regular

theorem recenter_twice (hx : Legal a.1 x) (hy : Legal (recenter a x).1 y) :
    recenter (recenter a x) y = recenter a y := by
  let C := Matrix.of a.1.2
  let S := res C (delta c a.1.1 x)
  let W := res (advance C S) (delta c x y)
  let T := res C (delta c a.1.1 y)
  have he := (of_regular hx).compose (of_regular hy)
  rw [show (recenter a x).1.1 = x from rfl,delta_add] at he
  have ht : T = S + (W + S*C*W + W*C*S + S*C*W*C*S) := he.res_eq
  have hf {I J : Type} (A : Matrix I (Block s c) K) (B : Matrix (Block s c) J K) :
      A*T*B = A*S*B + moveL C S A * W * moveR C S B := by
    rw [ht,move_transfer]
  let L := Matrix.of a.2.2.1
  let R := Matrix.of a.2.2.2
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (advance (advance C S) W : Matrix _ _ K) = advance C T
    conv_rhs => rw [advance,hf,← add_assoc]
    rfl
  · funext j
    change a.2.1 j + (L*S*R) j j + (moveL C S L * W * moveR C S R) j j =
      a.2.1 j + (L*T*R) j j
    rw [hf,Matrix.add_apply,add_assoc]
  · change (moveL (advance C S) W (moveL C S L) : Matrix _ _ K) = moveL C T L
    conv_rhs => rw [moveL,hf,← add_assoc]
    rfl
  · change (moveR (advance C S) W (moveR C S R) : Matrix _ _ K) = moveR C T R
    conv_rhs => rw [moveR,hf,← add_assoc]
    rfl

theorem Holds.trans (hx : Legal a.1 x) (hy : Holds (recenter a x) y) :
    Holds a y := by
  have he : Nonzero (recenter (recenter a x) y).2.1 := hy.2
  rw [recenter_twice hx hy.1] at he
  exact ⟨recenter_legal hx hy.1,he⟩

theorem Ready.recenter (ha : Ready g h z a) (hx : Allowed z a.1.1 x) (hl : Holds a x) :
    Ready g h z (Merge.recenter a x) := by
  refine ⟨hl.2,fun y hy hr => ?_⟩
  rw [recenter_twice hl.1 hr]
  apply ha.2 _ _ (recenter_legal hl.1 hr)
  intro i
  rcases hy i with hi|hi
  · rw [hi]; exact hx i
  · exact Or.inr hi

end Rank2.Merge
