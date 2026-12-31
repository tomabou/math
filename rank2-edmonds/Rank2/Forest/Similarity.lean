import Rank2.Forest.QSpace
import Rank2.Forest.Contract

/-! Stability of the normalized projectors and pivot positions under
changes of the common probe and simultaneous shifts along a tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Transfer

variable {m : ℕ} {K H U J : Type} [Field K] {B : Support m} {T : Tree B}
    {C D E : Mid m K} {b d z : Right m K}

structure Similar (T : Tree B) (C D : Mid m K) (b d : Right m K) : Prop where
  along : Coherent B b d
  ratios : ∀ i, B i = true → i ≠ T.root → T.ratio D d i = T.ratio C b i

theorem Similar.refl (T : Tree B) (C : Mid m K) (b : Right m K) :
    Similar T C C b b := ⟨⟨1,by simp⟩,fun _ _ _ => rfl⟩

theorem Similar.trans (h : Similar T C D b d) (h' : Similar T D E d z) :
    Similar T C E b z :=
  ⟨h.along.trans h'.along,fun _ hi hn => (h'.ratios _ hi hn).trans (h.ratios _ hi hn)⟩

theorem Similar.symm (h : Similar T C D b d) (hd : Live B d) :
    Similar T D C d b := by
  obtain ⟨k,hk,hk'⟩ := coherent_nonzero (T := T) h.along (hd _ T.mem)
  exact ⟨⟨k⁻¹,fun i hi => by rw [hk' i hi,inv_smul_smul₀ hk]⟩,
    fun _ hi hn => (h.ratios _ hi hn).symm⟩
theorem Similar.weight (h : Similar T C D b d) (i : Fin m) (hi : B i = true) :
    T.weight D d i = T.weight C b i := by
  refine T.descend (P := fun i => T.weight D d i = T.weight C b i) (by simp) ?_ i hi
  intro j hj hn ih
  rw [T.weight_step _ _ hj hn,T.weight_step C b hj hn,ih,h.ratios _ hj hn]

theorem Similar.predicted (h : Similar T C D b d) (hd : Live B d) :
    ∃ k : K, k ≠ 0 ∧ T.predicted D d = k • T.predicted C b := by
  obtain ⟨k,hk,hk'⟩ := coherent_nonzero (T := T) h.along (hd _ T.mem)
  refine ⟨k,hk,?_⟩
  ext u ⟨i,j⟩
  cases hi : B i
  · simp [Tree.predicted,hi]
  · change row (T.predicted D d) i u j = (k • row (T.predicted C b) i) u j
    rw [T.predicted_row _ _ hi,T.predicted_row C b hi,h.weight i hi,hk' i hi,
      perp_smul,smul_smul,smul_smul,mul_comm k]

theorem Similar.stable {S : Mid m K}
    (h : Similar T C (advance C S) b (moveR C S b)) (hd : Live B (moveR C S b)) :
    Stable T C S b := by
  obtain ⟨k,hk,hk'⟩ := coherent_nonzero (T := T) h.along (hd _ T.mem)
  refine ⟨k,hk,hk',fun i hi => ?_⟩
  rw [T.predicted_row _ _ hi,T.predicted_row C b hi,h.weight i hi,hk' i hi,
    perp_smul,smul_smul,smul_smul,mul_comm k]
theorem gate_similar {S : Mid m K} {j : Fin m} {x : K} {t : Fin m → K}
    (h : ¬Found T b C j t) (ho : T.Oriented C b) (hl : Live B b)
    (hj : col b j ≠ 0) (hS : Transfer.Resolves C (x • pin j) S)
    (hl' : Live B (moveR C S b)) :
    Similar T C (advance C S) b (moveR C S b) := by
  obtain ⟨k,hk,hk',_⟩ := gate_stable h ho hl hj hS hl'
  exact ⟨⟨k,hk'⟩,fun i hi _ => gate_ratio h ho hl hj hS hk hk' i hi⟩

theorem Similar.pivot (h : Similar T C D b d) (hd : Live B d) :
    T.outputPos d = T.outputPos b := by
  classical
  obtain ⟨k,hk,hk'⟩ := coherent_nonzero (T := T) h.along (hd _ T.mem)
  have he : d (T.root,0) () = k * b (T.root,0) () :=
    congrArg (fun z : Vec K => z 0 ()) (hk' _ T.mem)
  simp [Tree.outputPos,pivotIndex,he,hk]

theorem Similar.of_coherent (T : Tree B) (C : Mid m K)
    (h : Coherent B b d) (hd : Live B d) : Similar T C C b d := by
  obtain ⟨k,hk,hk'⟩ := coherent_nonzero (T := T) h (hd _ T.mem)
  refine ⟨h,?_⟩
  intro i hi hn
  simp only [Tree.ratio,orient,hk' i hi,hk' _ (T.stays i hi),Matrix.mul_smul,
    smul_wedge,wedge_smul,← mul_assoc,← mul_neg,mul_div_mul_left _ _ (mul_ne_zero hk hk)]
theorem Similar.reprobe [Fintype J] {R : Matrix (Line m) J K} {v : Matrix J Unit K}
    (h : Similar T C D b (R*v)) (hd : Live B (R*v))
    (hline : OnLine B d (actual R)) : Similar T C D b d :=
  h.trans ((Similar.of_coherent T D (hline.coherent v) hd).symm hd)

theorem scaled_output {a a' : Left m K} {p q r : Line m} {x : K} (hx : x ≠ 0)
    (he : a' = x • a) :
    (canonical B a b p q).output = (canonical B a' d p r).output := by
  ext i j
  simp only [Candidate.output,canonical,mul_unit,spike,Matrix.of_apply,he,
    Matrix.smul_apply,smul_eq_mul,mul_inv_rev]
  split
  · rw [mul_assoc,← mul_assoc x⁻¹,inv_mul_cancel₀ hx,one_mul]
  · simp

theorem Similar.output (h : Similar T C D b d) (hd : Live B d) :
    (canonical B (T.predicted C b) b (T.outputPos b) (T.inputPos b)).output =
      (canonical B (T.predicted D d) d (T.outputPos d) (T.inputPos d)).output := by
  rw [h.pivot hd]
  obtain ⟨k,hk,hk'⟩ := h.predicted hd
  exact scaled_output hk hk'

end Rank2.Forest
