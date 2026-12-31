import Rank2.Internal.Cayley
import Rank2.Internal.Displacement
import Rank2.Internal.Moments
import Rank2.Internal.Hankel
import Rank2.Internal.Local

/-! The converse to the extraction of moments for one or two blocks.
Degenerate or inactive terminals are allowed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer
variable {K : Type} [Field K] {m : ℕ} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Support m} {i j : Fin m}

theorem Single.pair (h : Single a C b i) : Pair a C b i i := by
  constructor <;> simp [mixed,cubic,quartic,h.second,h.third,h.fourth]

theorem Local.two (h : Local a C b s) (hi : s i = true) (hj : s j = true) :
    Pair a C b i j := by
  by_cases e : i = j
  · subst i; exact (h.single j hj).pair
  · exact h.pair _ _ e hi hj

theorem pair_rank (x y : K) (i j : Fin m) :
    (x • pin (K := K) i + y • pin (K := K) j).rank ≤ 4 := by
  let u := ({i,j} : Finset (Fin m))
  let v := u ×ˢ (Finset.univ : Finset (Fin 2))
  have hc : u.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hv : v.card ≤ 4 := by simp only [v,Finset.card_product,Finset.card_univ,Fintype.card_fin]; omega
  refine le_trans (Matrix.rank_le_card_of_support_subset _ v ?_) hv
  rw [Function.support_subset_iff']
  rintro ⟨p,q⟩ hp
  simp [v,u] at hp
  funext k
  change (x • pin (K := K) i + y • pin (K := K) j) (p,q) k = 0
  by_cases e : (p,q) = k
  · subst k; simp [pin_eq,Pencil.scales,hp.1,hp.2]
  · simp [pin_eq,Pencil.scales,e]

theorem Pair.second (h : Pair a C b i j) (hi : Single a C b i) (hj : Single a C b j) (x y : K) :
    let X : Mid m K := x • pin (K := K) i + y • pin (K := K) j
    (a * X * (C*X) * b : Matrix Unit Unit K) () () = 0 := by
  have h2 := h.ij
  unfold mixed at h2
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pin_hit, hi.second, hj.second]
  linear_combination x*y*h2

theorem Pair.third (h : Pair a C b i j) (hi : Single a C b i) (hj : Single a C b j) (x y : K) :
    let X : Mid m K := x • pin (K := K) i + y • pin (K := K) j
    (a * X * (C*X : Mid m K)^2 * b : Matrix Unit Unit K) () () = 0 := by
  have h3 := h.iij
  have h4 := h.ijj
  unfold cubic at h3 h4
  simp only [pow_two,Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pin_triple, hi.third, hj.third]
  linear_combination (x^2 : K)*y*h3 + x*(y^2 : K)*h4

set_option maxHeartbeats 1200000 in
theorem Pair.fourth (h : Pair a C b i j) (hi : Single a C b i) (hj : Single a C b j) (x y : K) :
    let X : Mid m K := x • pin (K := K) i + y • pin (K := K) j
    (a * X * (C*X : Mid m K)^3 * b : Matrix Unit Unit K) () () = 0 := by
  have h1 := hi.iiij h.ij h.iij
  have hf : mixed a C b j i = 0 := by simpa only [mixed,add_comm] using h.ij
  have h3 := hj.iiij hf h.ijj
  have h2 := h.iijj
  unfold quartic at h2
  simp only [pow_succ, pow_zero, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, pin_quadruple, hi.fourth, hj.fourth]
  linear_combination (x^3 : K)*y*h1 + (x^2 : K)*(y^2 : K)*h2 + x*(y^3 : K)*h3

theorem Pair.test (h : Pair a C b i j) (hi : Single a C b i) (hj : Single a C b j)
    (x y : K) {S : Mid m K} (hr : Resolves C (x • pin (K := K) i + y • pin (K := K) j) S) :
    a * S * b = 0 := by
  apply transfer_eq_zero hr (pair_rank x y i j)
  intro k hk
  ext u v
  cases u
  cases v
  interval_cases k
  · simp only [pow_zero,Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, pin_direct,hi.first,hj.first,smul_zero,
      add_zero,Matrix.zero_apply]
  · rw [pow_one]; exact h.second hi hj x y
  · exact h.third hi hj x y
  · exact h.fourth hi hj x y


open Pencil

theorem scales_pair {x : Fin m → K} (hx : ∀ k, k ≠ i → k ≠ j → x k = 0) :
    scales x = x i • pin (K := K) i + (if j = i then 0 else x j) • pin (K := K) j := by
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply]
  by_cases e : p = q
  · subst p
    by_cases h : q.1 = i
    · by_cases h' : q.1 = j
      · rw [← h,← h']; simp [pin_eq,scales]
      · have hij : i ≠ j := h ▸ h'
        simp [pin_eq,scales,h,hij]
    · by_cases h' : q.1 = j
      · have hji : j ≠ i := h' ▸ h
        simp [pin_eq,scales,h',hji]
      · simp [pin_eq,scales,h,h',hx _ h h']
  · simp [pin_eq,scales,e]

theorem Local.test_pair (h : Local a C b s) (hi : s i = true) (hj : s j = true)
    {x : Fin m → K} (hx : ∀ k, k ≠ i → k ≠ j → x k = 0)
    {S : Mid m K} (hr : Resolves C (scales x) S) : a * S * b = 0 := by
  rw [scales_pair hx] at hr
  exact (h.two hi hj).test (h.single _ hi) (h.single _ hj) _ _ hr

theorem Local.vanishes_pair (h : Local a C b s) (hi : s i = true) (hj : s j = true)
    {w : Support m} (hw : ∀ k, w k = true → k = i ∨ k = j) (t : Fin m → K) :
    Vanishes a C b w t := by
  apply vanishes_of_test
  intro L _ f x hx S hr
  apply (h.map f).test_pair hi hj _ hr
  intro k hki hkj
  apply hx
  cases he : w k
  · rfl
  · exact ((hw k he).elim hki hkj).elim

end Rank2.Internal
