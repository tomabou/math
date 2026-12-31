import Rank2.Prime.ParitySeat
import Rank2.Prime.ParitySplit

/-! Both columns of every chosen label are kept. The switching form on this
support has a square, nonsingular middle factor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {I B K : Type} [Field K] [DecidableEq I]
    {H : Matrix (I × Fin 2) (I × Fin 2) K} {X : Matrix B B K}
    {U : Matrix B (I × Fin 2) K} {s : I → Bool} {c : I → K}

abbrev Pick (s : I → Bool) := { i // s i = true }

def slot (s : I → Bool) := grow (Subtype.val : Pick s → I)

def slots (s : I → Bool) : Matrix (Pair I) (Pair (Pick s)) K := seat (slot s)

def slice (U : Matrix B (Pair I) K) (s : I → Bool) := U.submatrix id (slot s)

def restricted (s : I → Bool) (x : I → K) (i : I) := if s i then x i else 0

omit [DecidableEq I] in
theorem slot_inj (s : I → Bool) : Function.Injective (slot s) := by
  rintro ⟨⟨i,hi⟩,k⟩ ⟨⟨j,hj⟩,l⟩ h
  simp [slot,grow] at h
  simp [h]

variable [Fintype I]

theorem slots_ortho (s : I → Bool) :
    (slots s : Matrix (Pair I) (Pair (Pick s)) K)ᵀ *
      (slots s : Matrix (Pair I) (Pair (Pick s)) K) = (1 : Panel (Pick s) K) :=
  seat_ortho (slot_inj s)

theorem slots_proj (s : I → Bool) :
    (slots s : Matrix (Pair I) (Pair (Pick s)) K) * (slots s)ᵀ = (active s : Panel I K) := by
  apply seat_proj (s := fun i => s i.1) (slot_inj s)
  rintro ⟨i,k⟩
  constructor
  · exact fun h => ⟨(⟨i,h⟩,k),rfl⟩
  · rintro ⟨⟨j,l⟩,h⟩
    change (j.val,l) = (i,k) at h
    cases h
    exact j.property

theorem slice_eq (U : Matrix B (Pair I) K) (s : I → Bool) :
    slice U s = U * slots s := (seat_right _ _).symm

theorem dummy_slots (s : I → Bool) :
    (dummy s : Panel I K) * slots s = (0 : Matrix (Pair I) (Pair (Pick s)) K) := by
  rw [slots,seat_right]
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  by_cases h : i = j.val
  · subst i
    simp [dummy,skew,cell,slot,grow,j.property]
  · simp [dummy,skew,slot,grow,h]

theorem tilt_slots (s : I → Bool) (c : I → K) :
    tilt s c * slots s = (slots s : Matrix (Pair I) (Pair (Pick s)) K) := by
  ext i j : 1
  rw [tilt,Matrix.diagonal_mul]
  by_cases h : i = slot s j
  · subst i
    simp [dyad,slot,grow,j.1.property]
  · simp [slots,seat_at,h]

theorem active_tilt (s : I → Bool) (c : I → K) :
    (active s : Panel I K) * (tilt s c)ᵀ = active s := by
  rw [← slots_proj,Matrix.mul_assoc,← Matrix.transpose_mul,tilt_slots]

theorem restricted_keep (s : I → Bool) (c : I → K) :
    skew (restricted s c) * active s = skew (restricted s c) := by
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  rw [active,Matrix.mul_diagonal]
  by_cases h : i = j
  · subst j
    cases hs : s i <;> simp [skew,cell,restricted,switch,hs]
  · simp [skew,h]

theorem switch_slots (s : I → Bool) :
    skew (switch s : I → K) * slots s =
      (slots s : Matrix (Pair I) (Pair (Pick s)) K) * skew (1 : Pick s → K) := by
  have h : skew (switch s : I → K) * slots s =
      (slots s : Matrix (Pair I) (Pair (Pick s)) K) *
        ((slots s : Matrix (Pair I) (Pair (Pick s)) K)ᵀ * skew (switch s : I → K) * slots s) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,slots_proj]
    have he : (active s : Panel I K) * skew (switch s : I → K) = skew (switch s : I → K) := by
      ext ⟨i,k⟩ ⟨j,l⟩ : 1
      rw [active,Matrix.diagonal_mul]
      cases hs : s i <;> simp [switch,skew,cell,hs]
    rw [he]
  rw [h]
  congr 1
  rw [slots,seat_left,seat_right]
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  simp [slot,grow,skew,switch,i.property,Subtype.val_inj]

theorem switch_fact (s : I → Bool) :
    skew (switch s : I → K) =
      (slots s : Matrix (Pair I) (Pair (Pick s)) K) * skew (1 : Pick s → K) * (slots s)ᵀ := by
  rw [← switch_slots,Matrix.mul_assoc,slots_proj]
  exact (restricted_keep s (1 : I → K)).symm

theorem slice_form [Fintype B] (U : Matrix B (Pair I) K) (s : I → Bool) :
    U * skew (switch s : I → K) * Uᵀ = slice U s * skew (1 : Pick s → K) * (slice U s)ᵀ := by
  rw [switch_fact,slice_eq,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

end Rank2.Parity

