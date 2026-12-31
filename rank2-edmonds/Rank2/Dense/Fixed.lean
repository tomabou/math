import Rank2.Dense.Checked
import Rank2.Dense.Pair

/-! Work bounds on the *code* for one pivot test and one factor
entry. Neither bound refers to an execution or a rank promise. -/
set_option autoImplicit false
namespace Rank2.Audit.Dense
open Code
variable {n p m w b N : ℕ} {A : Wire}

structure Fixed (N w : ℕ) (q : Code A Scalar) : Prop where
  plain : Normal.Simple N q
  cost : q.longest ≤ w

variable {q r : Code A Scalar}

theorem Fixed.relax (hq : Fixed N w q) (h : w ≤ b) : Fixed N b q :=
  ⟨hq.plain,hq.cost.trans h⟩

theorem Fixed.zero (h : 1 ≤ w) : Fixed N w (Code.lit (A:=A) false) :=
  ⟨.lit _,by simpa only [longest] using h⟩

theorem Fixed.op (o : Arith) (hq : Fixed N w q) (hr : Fixed N b r) :
    Fixed N (w+(b+o.cost)) (.op o q r) :=
  ⟨.op _ hq.plain hr.plain,by rw [longest]; exact Nat.add_le_add hq.cost (Nat.add_le_add_right hr.cost _)⟩

def Scannable (N w : ℕ) (f : Lookup n p) := ∀ i j, Fixed N w (f i j)

variable {f : Lookup n p}

theorem fixed_initial (hn : n ≤ N) (hp : p ≤ N) : Scannable N 4 (initial n p) :=
  fun i j => ⟨.get j hp (.get i hn .arg),by simp [initial,Code.get,atIdx,longest]⟩

theorem Scannable.col (h : Scannable N w f) (d : Corner n p) (i : Fin n) :
    Fixed N (w+1) (left f d i) := by
  cases d with
  | none => exact .zero (by omega)
  | some z => exact (h i z.2).relax (by omega)

theorem Scannable.row (h : Scannable N w f) (d : Corner n p) (j : Fin p) :
    Fixed N (w+(w+2)) (right f d j) := by
  cases d with
  | none => exact .zero (by omega)
  | some z => exact .op .div (h z.1 j) (h z.1 z.2)

theorem fixed_reduced (hn : n ≤ N) (hp : p ≤ N) (d : Corner n p) :
    Scannable N 21 (reduced d) := by
  intro i j
  have h := fixed_initial hn hp
  exact (Fixed.op .sub (h i j) (.op .mul (h.col d i) (h.row d j))).relax (by decide)

theorem fixed_U (hn : n ≤ N) (hp : p ≤ N) (d e : Corner n p) (i : Fin n) (t : Fin 2) :
    Fixed N 44 (writeU d e i t) := by
  unfold writeU
  split
  · exact ((fixed_initial hn hp).col d i).relax (by decide)
  · exact ((fixed_reduced hn hp d).col e i).relax (by decide)

theorem fixed_V (hn : n ≤ N) (hp : p ≤ N) (d e : Corner n p) (t : Fin 2) (j : Fin p) :
    Fixed N 44 (writeV d e t j) := by
  unfold writeV
  split
  · exact ((fixed_initial hn hp).row d j).relax (by decide)
  · exact (fixed_reduced hn hp d).row e j

end Rank2.Audit.Dense
