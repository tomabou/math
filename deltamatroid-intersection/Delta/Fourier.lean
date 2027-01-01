module

public import Delta.Uneven

/-! Radix decomposition and orthogonality in a commutative ring.
In particular, cancellation of nonzero elements in the transform ring
is never assumed. -/
@[expose] public section

namespace Delta
namespace Fourier
open Finset
noncomputable section

variable {R : Type*} [CommRing R] {ρ n t m : ℕ} {z : R}

theorem period (h : z^n = 1) (k : ℕ) : z^(k % n) = z^k := by
  calc
    _ = z^(k % n + n * (k / n)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

def tr (z : R) (a : Fin n → R) (k : ℕ) := ∑ i, z^(k*i.val) * a i

theorem tr_period (h : z^n = 1) (a : Fin n → R) (k : ℕ) :
    tr z a (k % n) = tr z a k := by
  apply sum_congr rfl
  intro i _
  rw [pow_mul, period h, ← pow_mul]

def sectionAt (a : Fin (m*ρ) → R) (i : Fin ρ) (j : Fin m) := a (finProdFinEquiv (j,i))

theorem tr_split (z : R) (a : Fin (m*ρ) → R) (k : ℕ) :
    tr z a k = ∑ i : Fin ρ, z^(k*i.val) * tr (z^ρ) (sectionAt a i) k := by
  unfold tr
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [sectionAt,finProdFinEquiv_apply_val]
  rw [mul_add,pow_add,← pow_mul,show k*(ρ*j.val) = ρ*(k*j.val) by ring,mul_assoc]

/-- Only the last radix-sized groups require a cancellation identity. -/
structure Root (ρ t : ℕ) (z : R) : Prop where
  pos : 0 < ρ
  power : z^(ρ^t) = 1
  cancel : ∀ m, ρ^t = m*ρ → ∀ k, ¬ρ ∣ k → (∑ i : Fin ρ, z^((m*k)*i.val)) = 0

theorem Root.down (h : Root ρ (t+1) z) : Root ρ t (z^ρ) := by
  refine ⟨h.pos,?_,?_⟩
  · rw [← pow_mul,← pow_succ',h.power]
  intro m hm k hk
  have eq : ρ^(t+1) = (ρ*m)*ρ := by rw [pow_succ', hm, mul_assoc]
  refine Eq.trans ?_ (h.cancel _ eq k hk)
  exact sum_congr rfl fun i _ => by simp only [← pow_mul,mul_assoc]

theorem geometric (h : Root ρ t z) (l : ℕ) :
    (∑ i : Fin (ρ^t), z^(l*i.val)) = if ρ^t ∣ l then ↑(ρ^t : ℕ) else 0 := by
  by_cases hd : ρ^t ∣ l
  · rw [ite_eq_left hd]
    obtain ⟨b,rfl⟩ := hd
    simp [pow_mul,h.power]
  rw [ite_eq_right hd]
  induction t generalizing z with
  | zero => simp at hd
  | succ t ih =>
    let m := ρ^t
    have hh : (∑ i : Fin m, (z^ρ)^(l*i.val)) =
        if m ∣ l then (↑m : R) else 0 := by
      by_cases hm : m ∣ l
      · rw [ite_eq_left hm]
        obtain ⟨b,hb⟩ := hm
        have hp : (z^ρ)^m = 1 := h.down.power
        simp [hb,pow_mul,hp]
      rw [ite_eq_right hm]
      exact ih h.down hm
    rw [pow_succ]
    change (∑ i : Fin (m*ρ), z^(l*i.val)) = 0
    calc
      _ = tr z (fun _ : Fin (m*ρ) => 1) l := by simp [tr]
      _ = (∑ i : Fin ρ, z^(l*i.val)) * (∑ i : Fin m, (z^ρ)^(l*i.val)) := by
        rw [tr_split,Finset.sum_mul]
        simp [tr,sectionAt]
      _ = 0 := by
        rw [hh]
        split
        next hm =>
          obtain ⟨b,hb⟩ := hm
          have hn : ¬ρ ∣ b := by
            intro he
            apply hd
            rw [hb,pow_succ]
            exact Nat.mul_dvd_mul_left _ he
          rw [hb,h.cancel m (pow_succ _ _) b hn,zero_mul]
        next => rw [mul_zero]

theorem orthogonal (h : Root ρ t z) (i j : Fin (ρ^t)) :
    (∑ k : Fin (ρ^t), z^((ρ^t-i.val)*k.val) * z^(k.val*j.val)) =
    if j = i then (↑(ρ^t : ℕ) : R) else 0 := by
  have he : ρ^t ∣ ρ^t-i.val+j.val ↔ j = i := by
    constructor
    · intro hd
      obtain ⟨a,ha⟩ := hd
      have h₁ := i.isLt
      have h₂ := j.isLt
      by_cases h : 1 < a
      · have hh := Nat.mul_le_mul_left (ρ^t) h
        omega
      have : a = 1 := by
        have hn : a ≠ 0 := by intro e; rw [e,mul_zero] at ha; omega
        omega
      rw [this,mul_one] at ha
      exact Fin.ext (by omega)
    · intro e
      rw [e,Nat.sub_add_cancel i.isLt.le]
  calc
    _ = ∑ k : Fin (ρ^t), z^((ρ^t-i.val+j.val)*k.val) :=
      sum_congr rfl fun k _ => by rw [← pow_add,add_mul,mul_comm k.val]
    _ = _ := by simp only [geometric h,he]

theorem inverse (h : Root ρ t z) (a : Fin (ρ^t) → R) (i : Fin (ρ^t)) :
    tr z (fun k : Fin (ρ^t) => tr z a k.val) (ρ^t-i.val) = (↑(ρ^t : ℕ) : R)*a i := by
  simp only [tr,Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul,orthogonal h]
  simp

end
end Fourier
end Delta
