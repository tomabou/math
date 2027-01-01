import FastLDMI.Armed.Ceiling

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

def threshold (a k : ℕ) := a / k^2 + 1

theorem threshold_cap {a k : ℕ} (g : k^2 ≤ a) : threshold a k * k^2 ≤ 2 * a := by
  rw [threshold,add_mul,one_mul]; have := Nat.div_mul_le_self a (k^2); omega

theorem threshold_cover (a : ℕ) {k : ℕ} (v : 0 < k) : a ≤ threshold a k * k^2 := by
  have g := Nat.mod_add_div a (k^2)
  have h := Nat.mod_lt a (pow_pos v 2)
  rw [threshold,mul_comm,mul_add,mul_one]; omega

theorem cap_arithmetic {a k c : ℕ} (b : k^2 ≤ a) :
    40 * (a:ℤ) * k + 5 * (threshold a k:ℤ) * (k:ℤ)^2 * ((c*k:ℕ):ℤ) ≤
      (↑((40+10*c)*a*k) : ℤ) := by
  have m := Nat.mul_le_mul_right (c*k) (threshold_cap b)
  norm_cast
  nlinarith

theorem capped [DecidableEq K] {c : ℕ} (w : Given n c P Q C D h x L)
    (r : Correct n (c*D.card) P Q C D h x.q L (x.nodes h) z)
    (b : D.card^2 ≤ C.card) :
    total (touched (threshold C.card D.card) D) C x +
      total (touched (threshold C.card D.card) D) C z.out ≤
      (↑((40+10*c)*C.card*D.card):ℤ) := by
  obtain ⟨M,s,a⟩ := r
  have e := inter_eq_right.mpr w.subset
  have d := both w.scope w.marked s a (threshold C.card D.card) (by rw [e];exact w.nonempty)
  rw [e] at d
  rw [single _ w.root w.one]
  exact d.trans (cap_arithmetic b)


end
end FastLDMI.Armed
