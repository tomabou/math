import Rank2.Forest.ExposureSlot

/-! Naturality of the homogeneous slot tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {R T : Type} [CommRing R] [CommRing T]
    {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m R} {b : Right m R} {C : Mid m R}


theorem gate_map (f : R →+* T) (i j) :
    (gate a C b i j).map f = gate (a.map f) (C.map f) (b.map f) i j := by
  ext p q
  rcases p with p|⟨⟩ <;> rcases q with q|⟨⟩
  · rfl
  · rfl
  · rfl
  · exact map_zero f

theorem map_smul {I J : Type} (f : R →+* T) (c : R) (M : Matrix I J R) :
    (c • M).map f = f c • M.map f := by ext p q; simp

theorem map_adj {I : Type} [DecidableEq I] [Fintype I] (f : R →+* T)
    (M : Matrix I I R) : M.adjugate.map f = (M.map f).adjugate := f.map_adjugate M

theorem map_det {I : Type} [DecidableEq I] [Fintype I] (f : R →+* T)
    (M : Matrix I I R) : f M.det = (M.map f).det := f.map_det M

theorem remainder_map (f : R →+* T) (x r u t) :
    (remainder a C b x r u t).map f =
      remainder (a.map f) (C.map f) (b.map f) x r u t := by
  simp only [remainder,Matrix.map_sub f (map_sub f),map_smul,map_det,Matrix.map_mul,map_adj,
    gate_map]

theorem core_map (f : R →+* T) (x r u t) :
    (core a C b x r u t).map f = core (a.map f) (C.map f) (b.map f) x r u t := by
  rw [core,core,← remainder_map]; rfl

theorem Slot.read_map (f : R →+* T) (s : Slot m) :
    f (read a C b s) = read (a.map f) (C.map f) (b.map f) s := by
  cases s with
  | unit => exact map_one _
  | left | right => rfl
  | edge => exact Plain.signal_map _
  | mark => exact Plain.mark_map _
  | pivot i j => rw [read,read,map_det,gate_map]
  | fault x r u t p q => rw [read,read,←remainder_map]; rfl
  | enter x r u t p =>
    rw [read,read,←core_map]
    change ((core a C b x r u t * col b t).map f) p () = _
    rw [Matrix.map_mul]; rfl
  | leave x r u t p =>
    rw [read,read,←core_map]
    change ((row a u * core a C b x r u t).map f) () p = _
    rw [Matrix.map_mul]; rfl
  | minor x r u t => simp only [read,map_sub,map_mul,Plain.signal_map]

end Rank2.Expose

