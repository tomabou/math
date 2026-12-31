import Rank2.Forest.ExposureFault
import Rank2.Internal.PulsePair

/-! Pivot errors in raw coordinates are unchanged when the shifted
row belongs to the pivot row space, or the shifted column belongs to
the pivot column space. The statement uses exact matrix equalities. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


variable {z : K} {E : Mat2 K} {a' : Left m K} {C' : Mid m K} {b' : Right m K}

def Operation (a : Left m K) (C : Mid m K) (b : Right m K)
    (a' : Left m K) (C' : Mid m K) (b' : Right m K) (k : Fin m) :=
  ∃ T : Face K, ∀ i j, raw a' C' b' i j =
    raw a C b i j + raw a C b i k*T*raw a C b k j

theorem operation (hr : Resolves C (scales (spike k z)) S) (hz : a*S*b = 0) :
    Operation a C b (moveL C S a) (advance C S) (moveR C S b) k := by
  refine ⟨pad (Site.little (block C k k) z),fun i j => ?_⟩
  have h : row a k * Site.little (block C k k) z * col b k = 0 := by
    rw [Site.solve_eq hr,Site.lift] at hz
    rw [row_eq,col_eq]
    simpa only [Matrix.mul_assoc] using hz
  simp only [raw,pad,Matrix.fromBlocks_multiply,Matrix.fromBlocks_add,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,h,Star.displaced hr,
    Pulse.col_displaced hr,Pulse.row_displaced hr]

theorem reverse (hr : Resolves C (scales (spike k z)) S) (hz : a*S*b = 0) :
    Operation (moveL C S a) (advance C S) (moveR C S b) a C b k := by
  obtain ⟨T,ht,hc,ha,hb⟩ := Pulse.reversible hr a b
  have h : scales (spike k z) + scales (spike k (-z)) = 0 := by
    rw [← scales_add,show spike k z + spike k (-z) = 0 by
      ext i;by_cases h : i = k <;> simp [spike_apply,h]]
    ext i j;simp [scales]
  have he := (hr.compose ht).res_eq
  rw [h,(zero C).res_eq] at he
  have hw : moveL C S a*T*moveR C S b = 0 := by
    rw [← zero_add (moveL C S a*T*moveR C S b),← hz,← move_transfer,← he]
    simp [hz]
  have ho := operation ht hw
  rwa [hc,ha,hb] at ho

theorem Fault.zero (h : Fault a C b x r u t 0) :
    raw a C b u t = raw a C b u r*(raw a C b x r)⁻¹*raw a C b x t := by
  unfold Fault pad at h
  exact sub_eq_zero.mp (h.trans Matrix.fromBlocks_zero)

theorem Operation.row (h : Operation a C b a' C' b' k)
    (ho : (raw a C b x r)⁻¹*raw a C b x r = 1)
    (hi : (raw a' C' b' x r)⁻¹*raw a' C' b' x r = 1)
    (he : Fault a C b x r u t E) (hk : Fault a C b x r k t 0) :
    Fault a' C' b' x r u t E := by
  obtain ⟨T,hT⟩ := h
  let B := (raw a C b x r)⁻¹*raw a C b x t
  have hc : raw a C b k t = raw a C b k r * B := by rw [hk.zero];exact Matrix.mul_assoc ..
  have hh (H : (raw a C b x r)⁻¹*raw a C b x r = 1) :
      (raw a' C' b' x r)⁻¹ * raw a' C' b' x t = B := by
    have hg : raw a' C' b' x t = raw a' C' b' x r * B := by
      rw [hT,hT,hc,Matrix.add_mul,Matrix.mul_assoc _ (raw a C b k r)]
      unfold B
      rw [← Matrix.mul_assoc (raw a C b x r),mul_eq_one_comm.mp H,Matrix.one_mul]
    rw [hg,← Matrix.mul_assoc,hi,Matrix.one_mul]
  unfold Fault at *
  rw [Matrix.mul_assoc,hh ho,hT,hT,hc,Matrix.add_mul,
    Matrix.mul_assoc _ (raw a C b k r),add_sub_add_right_eq_sub]
  rw [Matrix.mul_assoc] at he
  exact he

theorem Operation.col (h : Operation a C b a' C' b' l)
    (ho : (raw a C b x r)⁻¹*raw a C b x r = 1)
    (hi : (raw a' C' b' x r)⁻¹*raw a' C' b' x r = 1)
    (he : Fault a C b x r u t E) (hl : Fault a C b x r u l 0) :
    Fault a' C' b' x r u t E := by
  obtain ⟨T,hT⟩ := h
  let B := raw a C b u r*(raw a C b x r)⁻¹
  have hc : raw a C b u l = B * raw a C b x l := hl.zero
  have hh : raw a' C' b' u r * (raw a' C' b' x r)⁻¹ = B := by
    have hg : raw a' C' b' u r = B * raw a' C' b' x r := by
      rw [hT,hT,hc,Matrix.mul_add,← Matrix.mul_assoc B,← Matrix.mul_assoc B]
      have ha : B*raw a C b x r = raw a C b u r := by
        unfold B
        rw [Matrix.mul_assoc,ho,Matrix.mul_one]
      rw [ha]
    rw [hg,Matrix.mul_assoc,mul_eq_one_comm.mp hi,Matrix.mul_one]
  unfold Fault
  rw [hh,hT,hT,hc,Matrix.mul_add,← Matrix.mul_assoc B,← Matrix.mul_assoc B,
    add_sub_add_right_eq_sub]
  exact he

end Rank2.Expose

