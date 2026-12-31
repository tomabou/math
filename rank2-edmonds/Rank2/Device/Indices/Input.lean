import Rank2.Device.Indices.Matrix
import Rank2.OnlineExtension.Storage
import Rank2.Dense.Precision
import Rank2.RightBasis.Bound

/-! Binary widths for the concrete initial dictionaries in the work
field. Both input encodings have a binary dimension header. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Rank2.Device.Indices
open Online Online.Address Assembly

variable {d n p m c r L : ℕ} {K : Type}

/-- The physical nested tables, including every pivot. -/
def InputFits (y : Storage (Rank2.Extension.Request d m) K) (b a : ℕ) :=
  Fits y.1 b ∧ MatrixFits y.2.1 a a ∧ MatrixFits y.2.2.1 a a ∧
    MatrixFits y.2.2.2 a a

theorem encode (z : Vector K d) (B : Buf m K) :
    InputFits (OnlineExtension.encode z B).val d.size (m.size+2) := by
  have h : (span (Line m)).size ≤ m.size+2 := product_size (Fin m) (Fin 2)
  have matrix (X : Matrix (Line m) (Line m) K) :
      MatrixFits (OnlineExtension.block X).val (m.size+2) (m.size+2) :=
    (collect_matrix (fun i j => Run.step (X i j) 16)).mono h h
  exact ⟨(Standard.collect (fun i : Fin d => Run.step (z.get i) 16)).bits,
    matrix B.1,matrix B.2.1,matrix B.2.2⟩

theorem box_size_bits (m : ℕ) : (span (Box m)).size ≤ m.size+3 := by
  rw [((line m).add (line m) : span (Box m) = Fintype.card (Box m)),box_size]
  exact mul_size m 4

theorem capacity_bits (c m : ℕ) :
    (capacity c m).size ≤ c.size+2*(width m).size+1 := by
  exact (mul_size c _).trans (by have := pow_size (width m) 2;omega)

/-- This bound can also be used before the reduction of the variable set. -/
structure Headers (n p m r c L : ℕ) : Prop where
  left : n.size ≤ L+3
  right : p.size ≤ L+3
  original : m.size ≤ L+3
  retained : (width r).size ≤ L+3
  total : (extent n p m).size ≤ L+3
  cells : ((m+1)*n*p).size ≤ 3*(L+3)
  box : (span (Box r)).size ≤ L+6
  alphabet : (capacity c r).size ≤ c.size+2*(L+3)+1
  loaded : ∀ {T : Type} (z : Vector T (capacity c r)) (B : Buf r T),
    InputFits (OnlineExtension.encode z B).val (c.size+2*(L+3)+1) (L+5)

theorem headers (h : (2+n+p+m).size ≤ L+3) (hr : r ≤ m) (c : ℕ) :
    Headers n p m r c L := by
  have hl (i : ℕ) (hi : i ≤ 2+n+p+m) := (Nat.size_le_size hi).trans h
  have h₁ := hl n (by omega)
  have h₂ := hl p (by omega)
  have h₃ := hl (m+1) (by omega)
  have h₄ := hl (width r) (by unfold width;omega)
  have h₅ := hl r (by omega)
  have hh := capacity_bits c r
  have hc : (capacity c r).size ≤ c.size+2*(L+3)+1 := by omega
  refine ⟨h₁,h₂,hl m (by omega),h₄,hl _ (by unfold extent; omega),
    ?_,(box_size_bits _).trans (by omega),hc,?_⟩
  · have := mul_size (m+1) n
    exact (mul_size _ _).trans (by omega)
  intro T z B
  obtain ⟨s,u,v,w⟩ := encode z B
  have hm : r.size+2 ≤ L+5 := by omega
  exact ⟨s.mono hc,u.mono hm hm,v.mono hm hm,w.mono hm hm⟩

theorem factors (a : Data n p m ℚ) (c : ℕ) :
    Headers n p m (RightBasis.size n p m) c (Precision.binaryLength a) :=
  headers (Precision.dimensions a) (RightBasis.size_le ..) _

theorem dense (a : Audit.Dense.Buffers n p m ℚ) (c : ℕ) :
    Headers n p m (RightBasis.size n p m) c (Audit.Dense.binary a) :=
  headers (Audit.Dense.dimension_le a) (RightBasis.size_le ..) _

end Rank2.Device.Indices
