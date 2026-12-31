import Rank2.Forest.Mirror
import Rank2.Internal.Pair

/-! A family of input lines preserved by every block kills all
one- and two-point transfers whose output rows annihilate the lines. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K : Type} [Field K] {B : Support m}
    {C : Mid m K} {a : Left m K} {b : Right m K} {i j k l : Fin m}

def Preserves (B : Support m) (C : Mid m K) (b : Right m K) :=
  ∀ i j, B i = true → B j = true → ∃ z : K, block C i j * col b j = z • col b i

theorem local_closed (hd : ∀ i, B i = true → direct a b i = 0)
    (h : Preserves B C b) : Local a C b B := by
  have step (i j) (hi : B i = true) (hj : B j = true) (u : Cov K)
      (hu : (u * col b i) () () = 0) : (u * block C i j * col b j) () () = 0 := by
    obtain ⟨z,hz⟩ := h i j hi hj
    rw [Matrix.mul_assoc,hz,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,hu,mul_zero]
  have hh {i j} (hi : B i = true) (hj : B j = true) : hit a C b i j = 0 :=
    step i j hi hj _ (hd i hi)
  have ht {i j k} (hi : B i = true) (hj : B j = true) (hk : B k = true) :
      triple a C b i j k = 0 := step j k hj hk _ (hh hi hj)
  have hq {i j k l} (hi : B i = true) (hj : B j = true) (hk : B k = true)
      (hl : B l = true) : quadruple a C b i j k l = 0 := step k l hk hl _ (ht hi hj hk)
  refine ⟨fun i hi => ⟨hd i hi,hh hi hi⟩,?_⟩
  intro i j _ hi hj
  constructor
  · rw [mixed,hh hi hj,hh hj hi,zero_add]
  · rw [cubic,ht hi hi hj,ht hi hj hi,ht hj hi hi,zero_add,zero_add]
  · rw [cubic,ht hj hj hi,ht hj hi hj,ht hi hj hj,zero_add,zero_add]
  · rw [quartic,hq hi hi hj hj,hq hi hj hi hj,hq hi hj hj hi,hq hj hi hi hj,
      hq hj hi hj hi,hq hj hj hi hi,zero_add,zero_add,zero_add,zero_add,zero_add]

theorem local_silent (hz : ∀ i, B i = true → row a i = 0) : Local a C b B := by
  constructor
  · intro i hi
    constructor <;> simp only [direct,hit,hz i hi,Matrix.zero_mul,Matrix.zero_apply]
  · intro i j _ hi hj
    constructor <;> simp only [mixed,cubic,quartic,hit,triple,quadruple,hz i hi,hz j hj,
      Matrix.zero_mul,Matrix.zero_apply,zero_add]

def outsideRow (π : Left m K) (C : Mid m K) (B : Support m) :=
  π * C * (1 - mask B K)

theorem row_inside (π : Left m K) (C : Mid m K) (hi : B i = true) :
    row (outsideRow π C B) i = 0 := by
  ext u v
  rw [outsideRow,Matrix.mul_sub,Matrix.mul_one,row_apply,Matrix.sub_apply,mul_mask]
  simp [hi]

theorem row_outside (π : Left m K) (C : Mid m K) (hi : B i = false) :
    row (outsideRow π C B) i = π * C * port i := by
  rw [← row_eq]
  ext u v
  rw [outsideRow,Matrix.mul_sub,Matrix.mul_one,row_apply,Matrix.sub_apply,mul_mask]
  simp [hi]

theorem masked_line {y z : Right m K} {c : K}
    (h : ∀ i, B i = true → col z i = c • col y i) :
    mask B K * z = c • (mask B K * y) := by
  ext ⟨i,j⟩ u
  rw [mask_mul,Matrix.smul_apply,mask_mul]
  cases hi : B i
  · simp
  · exact congrArg (fun x : Vec K => x j u) (h i hi)

theorem coherent_zero {π : Left m K} {w : Right m K} (hp : π * mask B K = π)
    (hz : π*b = 0) (h : Coherent B b w) : π * w = 0 := by
  obtain ⟨c,hc⟩ := h
  calc
    π*w = π*(mask B K * w) := by rw [← Matrix.mul_assoc,hp]
    _ = 0 := by rw [masked_line hc,Matrix.mul_smul,← Matrix.mul_assoc,hp,hz,smul_zero]

theorem Along.zero {π : Left m K} {v : Vec K} (h : Along B b C j v)
    (hp : π * mask B K = π) (hz : π*b = 0) (hj : B j = false) :
    row (outsideRow π C B) j * v = 0 := by
  obtain ⟨c,hc⟩ := h
  have he : Coherent B b (C*port j*v) := by
    refine ⟨c,fun i hi => ?_⟩
    rw [← hc i hi]
    simp only [col_eq,block_eq,Matrix.mul_assoc]
  rw [row_outside _ _ hj,Matrix.mul_assoc,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using coherent_zero hp hz he

end Rank2.Forest
