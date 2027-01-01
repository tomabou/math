module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators

/-! The problem and the change of variables for signed weights. -/
@[expose] public section

namespace Delta
open Matrix Finset
open scoped symmDiff
noncomputable section

variable {E F K : Type*} [Field F] [Field K]

structure Input (E F : Type*) [Field F] where
  A : Matrix E E F
  B : Matrix E E F
  S : Finset E
  T : Finset E
  w : E → ℤ
  skewA : Aᵀ = -A
  skewB : Bᵀ = -B

abbrev principal (A : Matrix E E F) (U : Finset E) : Matrix U U F :=
  A.submatrix Subtype.val Subtype.val

namespace Input
variable (I : Input E F)

def score (Z : Finset E) : ℤ := ∑ e ∈ Z, I.w e

variable [DecidableEq E]

def Feas (Z : Finset E) : Prop :=
  (principal I.A (Z ∆ I.S)).det ≠ 0 ∧ (principal I.B (Z ∆ I.T)).det ≠ 0

def Optimal (Z : Finset E) : Prop :=
  I.Feas Z ∧ ∀ Y, I.Feas Y → I.score Y ≤ I.score Z

def Sound (o : Option (Finset E)) : Prop := ∀ Z, o = some Z → I.Feas Z

/-- On an infeasible input the only correct result is none. -/
def Success (o : Option (Finset E)) : Prop :=
  match o with
  | none => ¬∃ Z, I.Feas Z
  | some Z => I.Optimal Z

def map (f : F →+* K) : Input E K where
  A := I.A.map f
  B := I.B.map f
  S := I.S
  T := I.T
  w := I.w
  skewA := by rw [← transpose_map, I.skewA]; ext; simp
  skewB := by rw [← transpose_map, I.skewB]; ext; simp

@[simp] theorem feas_map (f : F →+* K) (Z : Finset E) :
    (I.map f).Feas Z ↔ I.Feas Z := by
  change (f.mapMatrix (principal I.A (Z ∆ I.S))).det ≠ 0 ∧
    (f.mapMatrix (principal I.B (Z ∆ I.T))).det ≠ 0 ↔ _
  rw [← f.map_det, ← f.map_det, map_ne_zero_iff _ f.injective, map_ne_zero_iff _ f.injective]
  rfl

@[simp] theorem optimal_map (f : F →+* K) (Z : Finset E) :
    (I.map f).Optimal Z ↔ I.Optimal Z := by
  simp only [Optimal, feas_map]
  rfl

@[simp] theorem sound_map (f : F →+* K) (o : Option (Finset E)) :
    (I.map f).Sound o ↔ I.Sound o := by simp only [Sound, feas_map]

@[simp] theorem success_map (f : F →+* K) (o : Option (Finset E)) :
    (I.map f).Success o ↔ I.Success o := by
  cases o <;> simp only [Success, feas_map, optimal_map]

variable [Fintype E]

def negSet : Finset E := univ.filter fun e => I.w e < 0

def decode (U : Finset E) := U ∆ I.negSet

@[simp] theorem decode_decode (U : Finset E) : I.decode (I.decode U) = U :=
  symmDiff_symmDiff_cancel_right _ _

abbrev rho (e : E) := (I.w e).natAbs

def size : ℕ := Fintype.card E + ∑ e, I.rho e

def loss (U : Finset E) : ℕ := ∑ e, if e ∈ U then 0 else I.rho e

def positive : ℤ := ∑ e, max (I.w e) 0

theorem score_decode (U : Finset E) : I.score (I.decode U) = I.positive - I.loss U := by
  have h : I.score (I.decode U) = ∑ e, if e ∈ I.decode U then I.w e else 0 := by
    rw [sum_ite_mem, univ_inter]; rfl
  rw [h, positive, loss, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [decode, mem_symmDiff, negSet, mem_filter, mem_univ, true_and, rho]
  by_cases he : e ∈ U <;> by_cases hw : I.w e < 0 <;> simp [he, hw, abs_eq_max_neg] <;> omega

theorem normalized (U : Finset E) :
    I.Feas (I.decode U) ↔
      (principal I.A (U ∆ I.decode I.S)).det ≠ 0 ∧
      (principal I.B (U ∆ I.decode I.T)).det ≠ 0 := by
  unfold Feas decode
  rw [symmDiff_right_comm U I.negSet I.S, symmDiff_right_comm U I.negSet I.T,
      symmDiff_assoc, symmDiff_assoc]

def MinLoss (U : Finset E) : Prop :=
  I.Feas (I.decode U) ∧ ∀ V, I.Feas (I.decode V) → I.loss U ≤ I.loss V

theorem minLoss_iff (U : Finset E) : I.MinLoss U ↔ I.Optimal (I.decode U) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h Y hY
    have hh := h (I.decode Y) (by simpa)
    have he := I.score_decode (I.decode Y)
    rw [decode_decode] at he
    rw [he, score_decode]
    omega
  · intro h V hV
    have hh := h (I.decode V) hV
    rw [score_decode, score_decode] at hh
    omega

theorem minimal_exists (h : ∃ Z, I.Feas Z) :
    ∃ U, I.MinLoss U ∧ ∀ V, V ⊂ U → ¬ I.MinLoss V := by
  classical
  obtain ⟨Z, hZ⟩ := h
  obtain ⟨U, hU, hm⟩ := exists_min_image
    (univ.filter fun U => I.Feas (I.decode U)) I.loss ⟨I.decode Z, by simp [hZ]⟩
  have hu : I.MinLoss U := ⟨(mem_filter.mp hU).2, fun V hV => hm V (by simp [hV])⟩
  obtain ⟨W, hW, hmin⟩ := exists_min_image
    (univ.filter I.MinLoss) card ⟨U, by simp [hu]⟩
  exact ⟨W, (mem_filter.mp hW).2, fun V hV hv =>
    (card_lt_card hV).not_ge (hmin V (by simp [hv]))⟩

theorem unit_weight (h : ∀ e, I.w e = 1) (Z : Finset E) :
    I.score Z = ↑Z.card ∧ I.decode Z = Z ∧ I.loss Z = Fintype.card E - Z.card ∧
    I.size = 2 * Fintype.card E := by
  have hw : ∀ e, I.rho e = 1 := by simp [rho, h]
  have hz : I.loss Z = Zᶜ.card := by
    have hsum := sum_ite_mem univ Zᶜ (fun _ => (1 : ℕ))
    simpa [loss, hw, ite_not] using hsum
  simp [score, h, decode, negSet, hz, size, two_mul, card_compl]

end Input
end
end Delta
