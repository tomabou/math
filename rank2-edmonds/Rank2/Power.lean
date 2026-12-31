import Rank2.Expand

/-! Recursion to any tensor power, with work and height bounds. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.MM
open Code

structure Engine where
  I : Type
  J : Type
  S : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [fs : Fintype S]
  prog : Product I J S

attribute [instance] Engine.fi Engine.fj Engine.fs

namespace Formula
variable {i j k r L : ℕ} (F : Formula i j k r)

def power : ℕ → Engine
  | 0 => ⟨Unit, Unit, Unit, base⟩
  | t+1 =>
    let E := power t
    ⟨Fin i × E.I, Fin j × E.J, Fin k × E.S,
      F.expand E.prog⟩

theorem dims (t : ℕ) :
    Fintype.card (F.power t).I = i^t ∧ Fintype.card (F.power t).J = j^t ∧
    Fintype.card (F.power t).S = k^t := by
  induction t with
  | zero => 
    change Fintype.card Unit = i^0 ∧ Fintype.card Unit = j^0 ∧ Fintype.card Unit = k^0
    simp
  | succ t ih =>
    change Fintype.card (Fin i × (F.power t).I) = i^(t+1) ∧
      Fintype.card (Fin j × (F.power t).J) = j^(t+1) ∧
      Fintype.card (Fin k × (F.power t).S) = k^(t+1)
    simp only [Fintype.card_prod, Fintype.card_fin, ih.1, ih.2.1, ih.2.2, pow_succ',
      and_self]

theorem mat_scale (i j w : ℕ) {n m R : ℕ} (hnm : n*m ≤ R) (hn : n ≤ R) :
    matCost (i*n) (j*m) w ≤ matCost i j w * R := by
  unfold matCost
  calc
    _ = i*j*(w+2)*(n*m)+(i*2)*n := by ring
    _ ≤ i*j*(w+2)*R+(i*2)*R :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hnm) (Nat.mul_le_mul_left _ hn)
    _ = _ := by ring

theorem mix_scale (L a : ℕ) {n s R : ℕ} (hns : n*s ≤ R) (hn : n ≤ R) :
    mixWork L n s a ≤ mixWork L 1 1 a * R := by
  unfold mixWork
  simpa only [one_mul] using mat_scale 1 1 (linCost 4 L a) hns hn

theorem expand_scale (i j k r L w : ℕ) {n m s R : ℕ}
    (hnm : n*m ≤ R) (hns : n*s ≤ R) (hsm : s*m ≤ R)
    (hn : n ≤ R) (hs : s ≤ R) (hR : 1 ≤ R) :
    expandWork i j k r L n m s w ≤ r*w + expandWork i j k r L 1 1 1 0 * R := by
  have h₁ := mix_scale L (i*k) hns hn
  have h₂ := mix_scale L (k*j) hsm hs
  have h₃ := mat_scale i j (linCost 6 L r) hnm hn
  unfold expandWork oneWork joinWork
  rw [mul_one i, mul_one j]
  calc
    _ ≤ r*(mixWork L 1 1 (i*k)*R + mixWork L 1 1 (k*j)*R + w + 2*R) +
        matCost i j (linCost 6 L r)*R := by
      apply Nat.add_le_add _ h₃
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _)
        (Nat.le_mul_of_pos_right _ hR)
    _ = _ := by ring

structure Areas (i j k r : ℕ) : Prop where
  iPos : 0 < i
  jPos : 0 < j
  kPos : 0 < k
  ij : i*j ≤ r
  ik : i*k ≤ r
  kj : k*j ≤ r

theorem Areas.rPos (h : Areas i j k r) : 0 < r := (Nat.mul_pos h.iPos h.jPos).trans_le h.ij

def constant (i j k r L : ℕ) := 13 + expandWork i j k r L 1 1 1 0

theorem valid_power (hf : F.Bounded L) (ha : Areas i j k r) (t : ℕ) :
    Valid (F.power t).prog (constant i j k r L * (t+1)*r^t) (t * extra i j k r L) := by
  induction t with
  | zero =>
    simp only [power, pow_zero, mul_one, zero_mul]
    exact base_valid.weaken (by unfold constant; omega) le_rfl
  | succ t ih =>
    have step := valid_expand hf ih
    obtain ⟨hi,hj,hk⟩ := F.dims t
    rw [hi,hj,hk] at step
    have hn : i^t ≤ r^t := Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_right i ha.jPos).trans ha.ij) _
    have hs : k^t ≤ r^t := Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_right k ha.jPos).trans ha.kj) _
    have hab := fun {a b : ℕ} (h : a*b ≤ r) =>
      show a^t*b^t ≤ r^t from by rw [← mul_pow]; exact Nat.pow_le_pow_left h _
    refine step.weaken ?_ (by rw [Nat.succ_mul])
    apply (expand_scale _ _ _ _ _ _ (hab ha.ij) (hab ha.ik) (hab ha.kj) hn hs
      (Nat.one_le_pow _ _ ha.rPos)).trans
    have hc : expandWork i j k r L 1 1 1 0 ≤ constant i j k r L * r :=
      (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ ha.rPos)
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right (r^t) hc) _).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
end Formula
end Rank2.MM
