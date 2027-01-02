import NR15.Tier.EvenBasis
import NR15.Tier.EvenLift

/-! Indexing the postpivot dimensions of the ordinary even instance. -/
set_option autoImplicit false
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum
variable {F : Type} [Field F] (x : Input F)

abbrev B := Fin (black x)
abbrev Y := Fin (count x) × Bool
abbrev Site := Both (B x) (Y x)
abbrev P := Fin (even x).pairs

def initialPair (i : B x) : P x :=
  ⟨i.val, i.isLt.trans_le (Nat.le_add_right _ (count x))⟩

def candidatePair (j : Fin (count x)) : P x :=
  ⟨black x + j.val, Nat.add_lt_add_left j.isLt _⟩

theorem pair_cases (j : P x) :
    (∃ i, j = initialPair x i) ∨ (∃ k, j = candidatePair x k) := by
  have n : j.val < black x + count x := j.isLt
  by_cases h : j.val < black x
  · exact Or.inl ⟨⟨j.val,h⟩,rfl⟩
  · exact Or.inr ⟨⟨j.val-black x,by omega⟩,Fin.ext (by simp [candidatePair]; omega)⟩

def rowAxis : B x ⊕ B x → Fin (even x).rows
  | inl i => ⟨2*i.val, show _ < 2 * black x by omega⟩
  | inr i => ⟨2*i.val+1, show _ < 2 * black x by omega⟩

theorem rowAxis_inj : Function.Injective (rowAxis x) := by
  rintro (i|i) (j|j) h <;> simp [rowAxis,Fin.ext_iff] at h ⊢ <;> omega

theorem rowAxis_bij : Function.Bijective (rowAxis x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨rowAxis_inj x,?_⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  change black x + black x = 2*black x
  omega

def place : Site x → P x × Bool
  | inl (inl i) => (initialPair x i, false)
  | inl (inr i) => (initialPair x i, true)
  | inr (j,c) => (candidatePair x j,c)

theorem place_bij : Function.Bijective (place x) := by
  refine ⟨?_,?_⟩
  · rintro ((i|i)|⟨k,t⟩) ((j|j)|⟨l,u⟩) h <;>
      simp [place, initialPair, candidatePair, Fin.ext_iff] at h ⊢ <;>
      first | assumption | omega
  · rintro ⟨j,c⟩
    rcases pair_cases x j with ⟨i,rfl⟩ | ⟨k,rfl⟩
    · cases c
      · exact ⟨inl (inl i),rfl⟩
      · exact ⟨inl (inr i),rfl⟩
    · exact ⟨inr (k,c),rfl⟩

def locY (y : Y x) := 2*y.1.val+y.2.toNat

theorem locY_lt (y : Y x) : locY x y < 2 * count x := by
  rcases y with ⟨j,c⟩
  cases c <;> simp [locY] <;> omega

theorem locY_inj : Function.Injective (locY x) := by
  rintro ⟨j,c⟩ ⟨k,d⟩ h
  cases c <;> cases d <;> simp [locY, Fin.ext_iff] at h ⊢ <;> omega

def contactMatrix : Matrix (B x ⊕ B x) (Y x) F :=
  (even x).matrix.submatrix (rowAxis x) (fun j => place x (inr j))

def probe (i : Site x) : F :=
  test x (2*(place x i).1.val + (place x i).2.toNat)

theorem probe_real (j : Y x) :
    probe x (inr j) = if white x then 0 else
      if slot x (locY x j) < black x then 0 else whiteTest x (locY x j) := by
  have h := locY_lt x j
  have m : 2*black x+locY x j < 2*limit x := by unfold limit; omega
  change test x (2*(black x+j.1.val)+j.2.toNat) = _
  rw [show 2*(black x+j.1.val)+j.2.toNat = 2*black x+locY x j by unfold locY; ring,
      test,tab_in _ _ m]
  simp [testValue]

theorem probe_e (i : B x) :
    probe x (inl (inl i)) = if white x then blackTest x i.val else 0 := by
  have a : 2*i.val < 2*black x := by omega
  have m : 2*i.val < 2*limit x := by unfold limit; omega
  change test x (2*i.val+0) = _
  rw [add_zero,test,tab_in _ _ m]
  simp [testValue,a]

theorem probe_d (i : B x) : probe x (inl (inr i)) = 0 := by
  have a : 2*i.val+1 < 2*black x := by omega
  have m : 2*i.val+1 < 2*limit x := by unfold limit; omega
  change test x (2*i.val+1) = _
  rw [test,tab_in _ _ m]
  simp [testValue,a]

theorem probe_mono : MonoTrial (white x) (probe x) := by
  constructor
  · rintro h (b|b) <;> simp [probe_e, probe_d, h]
  · intro h y
    simp [probe_real, h]

theorem contact_at (r : B x ⊕ B x) (y : Y x) :
    contactMatrix x r y =
      if slot x (locY x y) < black x then unit (rowAxis x r).val (2 * slot x (locY x y) + 1)
      else if (rowAxis x r).val % 2 = 0 then contact x ((rowAxis x r).val/2) (locY x y) else 0 := by
  change (even x).matrix (rowAxis x r) (candidatePair x y.1, y.2) = _
  rw [even_at]
  have e : 2*(candidatePair x y.1).val+y.2.toNat = 2*black x+locY x y := by
    simp only [candidatePair, locY]
    ring
  rw [e]
  simp [evenValue]

end NR15.Tier.Builder
