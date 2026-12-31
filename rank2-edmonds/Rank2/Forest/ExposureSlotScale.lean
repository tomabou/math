import Rank2.Forest.ExposureSlotMap

/-! Every test is homogeneous, so clearing a common nonzero
denominator preserves exactly its zero set. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {R T : Type} [CommRing R] [CommRing T]
    {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m R} {b : Right m R} {C : Mid m R}


theorem gate_scale (c : R) (i j) :
    gate (c • a) (c • C) (c • b) i j = c • gate a C b i j := by
  ext p q
  rcases p with p|⟨⟩ <;> rcases q with q|⟨⟩
  · rfl
  · rfl
  · rfl
  · exact (smul_zero c).symm

theorem port_card : Fintype.card Port = 3 := by simp [Port]

theorem remainder_scale (c : R) (x r u t) :
    remainder (c • a) (c • C) (c • b) x r u t = c^4 • remainder a C b x r u t := by
  simp only [remainder,gate_scale,Matrix.det_smul,Matrix.adjugate_smul,port_card,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_sub]
  ring_nf

theorem core_scale (c : R) (x r u t) :
    core (c • a) (c • C) (c • b) x r u t = c^4 • core a C b x r u t := by
  rw [core,core,remainder_scale]
  rfl

theorem Slot.read_scale (c : R) (s : Slot m) :
    read (c • a) (c • C) (c • b) s = c^s.weight * read a C b s := by
  cases s with
  | unit => simp [read,weight]
  | left i p | right i p => simp [read,weight]
  | edge => exact Plain.signal_smul c
  | mark => exact Plain.mark_smul c
  | pivot i j => rw [read,read,weight,gate_scale,Matrix.det_smul,port_card]
  | fault x r u t p q => rw [read,read,remainder_scale]; rfl
  | enter x r u t p | leave x r u t p =>
    simp only [read,weight,core_scale,Plain.col_smul,Plain.row_smul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
    ring
  | minor x r u t => simp only [read,weight,Plain.signal_smul]; ring

end Rank2.Expose

