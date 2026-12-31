import Rank2.Forest.Certificate

/-!
# Projectors appearing in the three exterior tables

For disjoint candidates the ambient right projector restricts to the individual
right projectors. Thus the last check in (16) needs only columns outside B.
-/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest
open Matrix Internal

variable {I J H K : Type} [Field K] [Fintype H] {m : ℕ}

namespace Candidate

structure Supported (c : Candidate m K) : Prop where
  left : c.a * mask c.supp K = c.a
  right : mask c.supp K * c.b = c.b
  pivot : mask c.supp K * c.e = c.e
  dual : c.r * mask c.supp K = c.r

structure Normal (c : Candidate m K) : Prop extends Supported c where
  out : c.a * c.e = 1
  inp : c.r * c.b = 1

variable {c : Candidate m K}

theorem Supported.keeps (h : c.Supported) : mask c.supp K * c.output = c.output := by
  rw [output, ← Matrix.mul_assoc,h.pivot]

theorem Supported.kept (h : c.Supported) : c.output * mask c.supp K = c.output := by
  rw [output, Matrix.mul_assoc,h.left]

theorem Supported.erase {s : Support m} (h : c.Supported) (ha : Apart s c.supp) :
    mask s K * c.output = 0 := by
  rw [← h.keeps,← Matrix.mul_assoc,mask_orth ha,Matrix.zero_mul]

theorem Supported.erased {s : Support m} (h : c.Supported) (ha : Apart c.supp s) :
    c.output * mask s K = 0 := by
  rw [← h.kept,Matrix.mul_assoc,mask_orth ha,Matrix.mul_zero]

theorem Normal.output_idem (h : c.Normal) : c.output * c.output = c.output := by
  rw [output,Matrix.mul_assoc,← Matrix.mul_assoc c.a,h.out,Matrix.one_mul]

theorem Normal.input_idem (h : c.Normal) : c.input * c.input = c.input := by
  rw [input,Matrix.mul_assoc,← Matrix.mul_assoc c.r,h.inp,Matrix.one_mul]

theorem Normal.left_kills (h : c.Normal) :
    c.a * (mask c.supp K - c.output) = 0 := by
  rw [Matrix.mul_sub,h.left,output,← Matrix.mul_assoc,h.out,Matrix.one_mul,sub_self]

theorem Normal.right_kills (h : c.Normal) :
    (mask c.supp K - c.input) * c.b = 0 := by
  rw [Matrix.sub_mul,h.right,input,Matrix.mul_assoc,h.inp,Matrix.mul_one,sub_self]

end Candidate

structure DisjointFamily (c : H → Candidate m K) (passive blocked : Support m) : Prop where
  apart : ∀ i j, i ≠ j → Apart (c i).supp (c j).supp
  inactive : ∀ i, Apart passive (c i).supp
  bad : ∀ i, Apart blocked (c i).supp
  separate : Apart passive blocked
  supported : ∀ i, (c i).Supported

namespace DisjointFamily

variable {c : H → Candidate m K} {passive blocked : Support m}

theorem erase (h : DisjointFamily c passive blocked) :
    mask passive K * projection c passive blocked = 0 := by
  rw [projection,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,Matrix.mul_add,
    mask_idem,mask_orth h.separate,Matrix.mul_sum,
    Finset.sum_eq_zero (fun i _ => (h.supported i).erase (h.inactive i))]
  simp

theorem erase' (h : DisjointFamily c passive blocked) :
    projection c passive blocked * mask passive K = 0 := by
  rw [projection,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.add_mul,
    mask_idem,mask_orth h.separate.symm,Matrix.sum_mul,
    Finset.sum_eq_zero (fun i _ => (h.supported i).erased (h.inactive i).symm)]
  simp

theorem left (h : DisjointFamily c passive blocked) (i : H) :
    mask (c i).supp K * projection c passive blocked = mask (c i).supp K - (c i).output := by
  classical
  rw [projection,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,Matrix.mul_add,
    mask_orth (h.inactive i).symm,mask_orth (h.bad i).symm,Matrix.mul_sum,
    Finset.sum_eq_single i]
  · rw [(h.supported i).keeps,zero_add,zero_add]
  · exact fun j _ hj => (h.supported j).erase (h.apart i j hj.symm)
  · simp

theorem right (h : DisjointFamily c passive blocked) (i : H) :
    projection c passive blocked * mask (c i).supp K = mask (c i).supp K - (c i).output := by
  classical
  rw [projection,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.add_mul,
    mask_orth (h.inactive i),mask_orth (h.bad i),Matrix.sum_mul,
    Finset.sum_eq_single i]
  · rw [(h.supported i).kept,zero_add,zero_add]
  · exact fun j _ hj => (h.supported j).erased (h.apart j i hj)
  · simp

theorem outside_iff (h : DisjointFamily c passive blocked) (C : Mid m K) (i : H) :
    (c i).outside C (projection c passive blocked) ↔
      (mask (c i).supp K - (c i).input) * C * projection c passive blocked *
        (1 - mask (c i).supp K) = 0 := by
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,
    Matrix.mul_assoc _ (projection c passive blocked),h.right,
    Candidate.outside,Matrix.mul_assoc _ (mask (c i).supp K),h.left]

end DisjointFamily

end Rank2.Forest
