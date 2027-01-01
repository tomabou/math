import WLMI.Circuits.FamilyWave
import WLMI.Tensors.Tradeoff

/-! # The cycle for generated maps -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {l m n h t u v d j k r : ℕ}
variable {a b c e : ℕ}

namespace Cycle

theorem gain_one {s : ℚ} (hs : 0 < s) (hk : (k:ℚ) ≤ s) :
    (1+1/s)^k ≤ (2*s+k)/(2*s-k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,add_zero,sub_zero,pow_zero,div_self (by positivity : 2*s ≠ 0),le_refl]
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    have hm : 0 < 2*s-k := by linarith
    have hp : 0 < 2*s-(k+1) := by linarith
    rw [pow_succ,Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_right (ih (by linarith)) (by positivity : 0 ≤ 1+1/s)).trans
    field_simp
    nlinarith [sq_nonneg (k:ℚ),show (0:ℚ) ≤ k by positivity]

theorem gain_many {s : ℚ} (hs : 0 < s) (hk : (k:ℚ) ≤ s) (he : s ≤ (j+1)*(h:ℚ)) :
    (((j:ℚ)+2)/(j+1))^(2*k) ≤ ((2*s+k)/(2*s-k))^(2*h) := by
  have e : ((j:ℚ)+2)/(j+1) ≤ (1+1/s)^h := calc
    _ ≤ 1+(h:ℚ)*(1/s) := by field_simp; linarith
    _ ≤ _ := one_add_mul_le_pow (by linarith [show (0:ℚ) ≤ 1/s by positivity]) h
  apply (pow_le_pow_left₀ (by positivity) e (2*k)).trans
  rw [← pow_mul,show h*(2*k)=k*(2*h) by ring,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (gain_one hs hk) _

theorem gain_nat {s : ℕ} (hs : 0 < s) (hk : k ≤ s) (he : s ≤ (j+1)*h) :
    ((2*s-k)^2)^h*(j+2)^(2*k) ≤ ((2*s+k)^2)^h*(j+1)^(2*k) := by
  have hq := gain_many (k:=k) (j:=j) (h:=h) (s:=(s:ℚ)) (by exact_mod_cast hs)
    (by exact_mod_cast hk) (by exact_mod_cast he)
  have hpos : (0:ℚ) < 2*s-k := by
    have : (k:ℚ) ≤ s := by exact_mod_cast hk
    linarith [show (0:ℚ) < s by exact_mod_cast hs]
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm] at hq
  rw [← pow_mul,← pow_mul]
  have hh : k ≤ 2*s := by omega
  exact_mod_cast (by
    rw [Nat.cast_sub hh]
    push_cast
    exact hq :
      (↑(2*s-k) : ℚ)^(2*h)*(↑j+2)^(2*k) ≤ (2*↑s+↑k)^(2*h)*(↑j+1)^(2*k))

def rangeC (j k : ℕ) : Shape ℤ := C ((j+1)^(2*k))
def input (j t r m : ℕ) := path t r (j*t) (j*r) m ^ (t+r)
def hull (j t r m : ℕ) := axes t r (j*(t+r)+m+1) ^ (t+r)

theorem turn_many (ht : 1 ≤ t) (hr : 1 ≤ r) (j : ℕ) (hm : m < t+r) :
    Arrow (lower t r (j*t) (j*r) m ^ (t+r) * rangeC j (gap t r m))
      (input j t r m * rangeC (j+1) (gap t r m)) := by
  have h := (turn ht hr (j*t) (j*r) hm.le).pow (t+r)
  have gh := gap_le t r m
  have hp : 1 ≤ (2*(j*t+j*r+m+1)-gap t r m)^2 := Nat.one_le_pow _ _ (by omega)
  rw [mul_pow,mul_pow,C_pow hp,C_pow (Nat.one_le_pow _ _ (by omega))] at h
  exact h.gain (Nat.one_le_pow _ _ hp) (Nat.one_le_pow _ _ (by omega))
    (Nat.one_le_pow _ _ (by omega)) (gain_nat (by omega) (by omega) (by
      rw [Nat.add_mul,Nat.mul_add j,one_mul]; omega))

theorem can_pow {X : Shape ℤ} (h : Cancel X) (n : ℕ) : Cancel (X^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro P Q h
    simpa using h
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem can_hull (j t r m : ℕ) : Cancel (hull j t r m) :=
  by
    unfold hull axes
    apply can_pow
    exact Cancel.mul (Cancel.A (Nat.one_le_pow _ _ (by omega)))
      (Cancel.B (Nat.one_le_pow _ _ (by omega)))

theorem addC (j m n : ℕ) :
    rangeC j (m+n) = rangeC j m * rangeC j n := by
  rw [rangeC,rangeC,rangeC,mul_add,pow_add,
    C_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))]

theorem unitC (j : ℕ) : rangeC j 0 = 1 := by simp [rangeC]

theorem run (ht : 1 ≤ t) (hr : 1 ≤ r) (j : ℕ) (hm : m ≤ t+r) :
    Arrow (input j t r m * (hull j t r 0 * rangeC j (total t r m)))
      (input j t r 0 * (hull j t r m * rangeC (j+1) (total t r m))) := by
  induction m with
  | zero =>
    have he : total t r 0 = 0 := by simp [total]
    rw [he,unitC,unitC]
    exact Arrow.id _
  | succ m ih =>
    have a := (move t r (j*t) (j*r) m).pow (t+r)
    rw [mul_pow,mul_pow,← mul_add] at a
    rw [show j*(t+r)+m+2 = j*(t+r)+(m+1)+1 by omega] at a
    have h₁ := a.mul (Arrow.id (rangeC j (gap t r m)))
    have h₂ := (turn_many ht hr j hm).mul (Arrow.id (hull j t r (m+1)))
    have g : Arrow (input j t r (m+1) * (hull j t r m * rangeC j (gap t r m)))
        (input j t r m * (hull j t r (m+1) * rangeC (j+1) (gap t r m))) := by
      apply Arrow.chain (A₂:=lower t r (j*t) (j*r) m ^ (t+r) *
        rangeC j (gap t r m) * hull j t r (m+1))
      · unfold input hull
        convert h₁ using 1 <;> ac_rfl
      · convert h₂ using 1; ac_rfl
    have q := g.mul (Arrow.id (hull j t r 0 * rangeC j (total t r m)))
    have f := (ih (by omega)).mul (Arrow.id (hull j t r (m+1) * rangeC (j+1) (gap t r m)))
    rw [total_step,addC,addC (j+1)]
    apply can_hull j t r m
    apply Arrow.chain (A₂:=input j t r m * (hull j t r 0 * rangeC j (total t r m)) *
        (hull j t r (m+1) * rangeC (j+1) (gap t r m)))
    · convert q using 1 <;> ac_rfl
    · convert f using 1; ac_rfl

def system (t r j : ℕ) := bothSides t r (j*t) (j*r) ^ (t+r)
def funds (t r j : ℕ) := hull j t r 0 * rangeC j (t*r)

theorem transition (ht : 1 ≤ t) (hr : 1 ≤ r) (j : ℕ) :
    Arrow (system t r (j+1)*funds t r j)
      (system t r j * funds t r (j+1)) := by
  have h := run ht hr j (le_refl _)
  rw [total_sum,input,input,begin_path,end_path,
    show hull j t r (t+r) = hull (j+1) t r 0 by
      unfold hull; rw [add_mul,one_mul,add_zero]] at h
  rw [system,add_mul,add_mul,one_mul,one_mul]
  exact h

theorem series (ht : 1 ≤ t) (hr : 1 ≤ r) (j : ℕ) :
    Arrow (system t r j) (funds t r j) := by
  induction j with
  | zero =>
    simp [system,funds,bothSides,hull,axes,rangeC]
    exact Arrow.id _
  | succ j ih =>
    apply Cancel.mul (can_hull j t r 0) (Cancel.C (n:=(j+1)^(2*(t*r)))
      (Nat.one_le_pow _ _ (by omega)))
    apply (transition ht hr j).chain
    rw [mul_comm (funds t r (j+1))]
    exact ih.mul (Arrow.id _)

theorem axes_pow {s : ℕ} (hs : 1 ≤ s) (t r h : ℕ) :
    axes t r s ^ h = A (s^(2*t*h)) * B (s^(2*r*h)) := by
  rw [axes,mul_pow,A_pow (Nat.one_le_pow _ _ hs),B_pow (Nat.one_le_pow _ _ hs),
    ← pow_mul,← pow_mul]

theorem seed (t r a b : ℕ) :
    Arrow (D ((2*(a+b+1))^(2*t*(t+r)) * (2*(a+b+1))^(2*r*(t+r))))
      (bothSides t r a b ^ (t+r) * axes t r 2 ^ (t+r)) := by
  have h := (((left_start a b).pow t).mul ((right_start a b).pow r)).pow (t+r)
  generalize he : 2*(a+b+1) = s at h ⊢
  have hs : 1 ≤ s := by omega
  simp only [mul_pow,D_pow (Nat.one_le_pow _ _ hs),
    D_pow (Nat.one_le_pow t _ (Nat.one_le_pow _ _ hs)),
    D_pow (Nat.one_le_pow r _ (Nat.one_le_pow _ _ hs)),
    A_pow (show 1 ≤ 2^2 by decide),B_pow (show 1 ≤ 2^2 by decide),
    A_pow (Nat.one_le_pow t _ (show 1 ≤ 2^2 by decide)),
    B_pow (Nat.one_le_pow r _ (show 1 ≤ 2^2 by decide))] at h
  rw [D_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)),
    bothSides,mul_pow (left a b ^ t) (right a b ^ r),axes_pow (by decide)]
  simp only [← pow_mul] at h ⊢
  convert h using 1; ac_rfl

theorem finish (t r j : ℕ) :
    funds t r j * axes t r 2 ^ (t+r) =
    B ((2*(j*(t+r)+1))^(2*r*(t+r))) * A ((2*(j*(t+r)+1))^(2*t*(t+r))) *
    C ((j+1)^(2*(t*r))) := by
  rw [funds,hull,add_zero,axes_pow (by omega),axes_pow (by decide),rangeC,
    mul_pow,mul_pow,A_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by omega)),
    B_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by omega))]
  ac_rfl

theorem schedule (ht : 1 ≤ t) (hr : 1 ≤ r) (j : ℕ) :
    let s := 2*(j*(t+r)+1)
    let x := s^(2*r*(t+r))
    let y := s^(2*t*(t+r))
    Arrow (D (x*y)) (B x*A y*C ((j+1)^(2*(t*r)))) := by
  have h := seed t r (j*t) (j*r)
  rw [← mul_add,mul_comm ((2*(j*(t+r)+1))^(2*t*(t+r)))] at h
  have g := (series ht hr j).mul (Arrow.id (axes t r 2 ^ (t+r)))
  rw [finish] at g
  exact h.chain g

end Cycle
end WLMI.Design
end

/-! # Reusing compiled auxiliary axes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open Weave Filter Function Finset
open scoped Classical

variable {P Q S T : Family} {f g u' v' z r a' : ℕ → ℕ} {n : ℕ}

theorem Moves.reuse (h : Moves (P*T) (Q*T)) (d : ℕ) : Moves (P^d*T) (Q^d*T) := by
  induction d with
  | zero => simp only [pow_zero,one_mul]; exact Moves.id _
  | succ d ih =>
    have a := h.mul (Moves.id (P^d))
    have b := ih.mul (Moves.id Q)
    rw [pow_succ,pow_succ]
    apply Moves.chain (G:=P^d*T*Q)
    · apply a.adjust <;> ac_rfl
    · apply b.adjust <;> ac_rfl

theorem lift_temp (h : Pos f) (he : Expo f) :
    Moves (hh f) (aa (fun i => f i*f i)*bb f) := by
  have q := Moves.restrictC he (Expo.const 1) (Pos.const le_rfl) h
  rw [cc_one] at q
  rw [aa_mul he he h h]
  have w := (((Moves.release f).mul (Moves.id (aa f))).mul (Moves.id (bb f))).mul q
  rw [mul_one] at w
  exact w

theorem drop_temp (h : Pos f) (he : Expo f) :
    Moves (dd (fun i => f i^3) * cc f) (hh f) := by
  have q := (Moves.release f).swap
  rw [flip_dd,flip_aa] at q
  rw [dd_pow he h,pow_succ,pow_two]
  exact (((Moves.id _).mul (Moves.release f)).mul q).mul (Moves.id _)

theorem Boost {U V : Shape ℤ} (h : Arrow U V) :
    ∃ (d : ℕ) (v a u : ℕ → ℕ), 1 ≤ d ∧ Pos v ∧ Expo v ∧ Pos a ∧ Poly a ∧ Pos u ∧ Expo u ∧
      (∀ᶠ n in atTop, v n ≤ 2^(d*n) ∧ u n ≤ 2^(d*n)) ∧
      Moves (powers U ^ d*dd a*cc u*hh v) (powers V ^ d*hh v) := by
  obtain ⟨v,a,u,hv,ev,ha,ea,hu,tu,h⟩ := h 1 le_rfl
  have eu := tu.expo le_rfl
  obtain ⟨k,hk⟩ := ev
  let d := k+1
  refine ⟨d,v,fun n => a n^d,fun n => u n^d,by unfold d; omega,hv,⟨k,hk⟩,ha.pow d,ea.pow d,
    hu.pow d,eu.pow d,?_,?_⟩
  · filter_upwards [tu,hk] with n e h
    rw [pow_one] at e
    rw [mul_comm d n,pow_mul]
    exact ⟨h.trans (Nat.pow_le_pow_right (by positivity) (by unfold d; omega)),
      Nat.pow_le_pow_left e _⟩
  have h₁ : Moves (powers U * dd a * cc u * hh v) (powers V * hh v) := by
    convert h using 1; ac_rfl
  have h₂ := h₁.reuse d
  simpa only [dd_pow ea.expo ha,cc_pow eu hu,mul_pow] using h₂

end WLMI.Design
end
