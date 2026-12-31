import Rank2.UniformDense.Prepare
import Rank2.Dense.Precision

/-! Bit bounds for the same loops. Each scalar load, constant and
arithmetic result has contributed to the scalar monitor. We also bound
the unreduced integer representatives of operations on such operands,
and all dimensions, loop counters and accumulated work. -/
set_option autoImplicit false
namespace Rank2.UniformDense
open Audit.Dense
variable {n p m b : ℕ} {a : Buffers n p m ℚ}
    {v : Input ℚ n p m} {r : Run (Output ℚ n p m)}

theorem native_rational (hp : Promise 2 (buffers v)) :
    Run.Meets (native bits v) (native (fun _ => 0) v).val (nativeW n p m)
      (ceiling (length (buffers v))) ∧
    Spec rational (length (buffers v)) (buffers v) (native bits v).val := by
  have hu := native_ok (low _) hp
  rw [height_rational] at hu
  exact ⟨⟨(native_same v).val,hu.work,hu.peak⟩,hu.val⟩

theorem uniform_rational (hp : Promise 2 a) :
    Run.Meets (uniform bits a) (uniform (fun _ => 0) a).val (budget n p m)
      (ceiling (length a)) ∧
    Spec rational (length a) a (uniform bits a).val := by
  have hu := uniform_ok (low _) hp
  rw [height_rational] at hu
  exact ⟨⟨(uniform_same a).val,hu.work,hu.peak⟩,hu.val⟩

open Precision (Stored Temporary scalar temporary)

/-- Besides rational storage this covers every index up to the total
budget plus all dimensions. The field bound also covers **any** binary
arithmetic operation on two operands under the measured peak. -/
structure Safe (a : Buffers n p m ℚ) (r : Run (Output ℚ n p m)) (b : ℕ) : Prop where
  input : Stored b (Buffers n p m) a
  result : Stored b (Data n p m) (decode r.val)
  peak : r.peak ≤ b
  counters : ∀ i : ℕ, i ≤ r.work + (2+n+p+m) → i.size ≤ b
  reduced : ∀ x : ℚ, bits x ≤ r.peak → Stored b Scalar x
  scratch : ∀ x y : ℚ, bits x ≤ r.peak → bits y ≤ r.peak → ∀ o, Temporary b o x y

/-- Every product or difference whose run occurs under the reported
peak has the raw bound for its own two operands. -/
theorem Safe.binary (hs : Safe a r b) (o : Binary) (x y : Run ℚ)
    (ht : (UniformDense.binary bits o x y).peak ≤ r.peak) :
    Temporary b o.tag x.val y.val ∧
      (UniformDense.binary bits o x y).val = o.tag.eval x.val y.val := by
  obtain ⟨hx,hy⟩ := binary_peak bits o x y
  exact ⟨hs.scratch _ _ (hx.trans ht) (hy.trans ht) _,by cases o <;> rfl⟩

theorem Safe.inverse (hs : Safe a r b) (x : Run ℚ)
    (hx : x.val ≠ 0) (ht : (invert bits x).peak ≤ r.peak) :
    Temporary b .div 1 x.val ∧ (invert bits x).val = Arith.div.eval 1 x.val := by
  obtain ⟨ho,hv⟩ := invert_peak bits x hx
  exact ⟨hs.scratch _ _ (ho.trans ht) (hv.trans ht) _,
    by simp only [invert,pass,Arith.eval,ite_eq_right hx,Run.step]⟩

theorem counter_bound (a : Buffers n p m ℚ) :
    (budget n p m + (2+n+p+m)).size ≤ ceiling (Audit.Dense.binary a) := by
  let L := Audit.Dense.binary a
  have ht : (m+1)*n*p ≤ L := (volume a).trans (length_le a)
  have he : L < 2^L := Nat.lt_two_pow_self
  have hd : 2+n+p+m < 2^(L+3) := Nat.size_le.mp (dimension_le a)
  rw [pow_add] at hd
  have hb : budget n p m + (2+n+p+m) < 2^(L+13) := by
    rw [pow_add]
    norm_num at hd ⊢
    unfold budget extent
    omega
  exact (Nat.size_le.mpr hb).trans (show L+13 ≤ 8*L+36 by omega)

theorem safe (hw : r.work ≤ budget n p m) (hb : r.peak ≤ ceiling (length a))
    (hs : Spec rational (length a) a r.val) : Safe a r (ceiling (Audit.Dense.binary a)) := by
  have he := length_le a
  have hl : ceiling (length a) ≤ ceiling (Audit.Dense.binary a) := by unfold ceiling;omega
  have h := hb.trans hl
  refine ⟨fun k i j => scalar ((low a k i j).trans (by unfold ceiling;omega)),
    ?_,h,?_,fun _ hu => scalar (hu.trans h),
    fun _ _ hu hv => temporary (scalar (hu.trans h)) (scalar (hv.trans h))⟩
  · exact ⟨fun i j => scalar ((hs.short.1 i j).trans hl),
      fun k i j => scalar ((hs.short.2.1 i (k,j)).trans hl),
      fun k i j => scalar ((hs.short.2.2 (k,i) j).trans hl)⟩
  intro i hi
  exact Precision.sub_size (hi.trans (Nat.add_le_add_right hw _)) (counter_bound a)

theorem native_safe (hp : Promise 2 (buffers v)) :
    Safe (buffers v) (native bits v) (ceiling (Audit.Dense.binary (buffers v))) := by
  obtain ⟨h,hs⟩ := native_rational hp
  exact safe (h.2.1.trans (by unfold nativeW budget;ring_nf;omega)) h.2.2 hs

theorem uniform_safe (hp : Promise 2 a) :
    Safe a (uniform bits a) (ceiling (Audit.Dense.binary a)) := by
  obtain ⟨h,hs⟩ := uniform_rational hp
  exact safe h.2.1 h.2.2 hs

end Rank2.UniformDense
