import SCPoly
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

/-!
# Bounded polynomial division and Bézout reduction

Each loop has exactly d+1 slots. Once its guard becomes false it keeps
the state unchanged. No polynomial division, gcd, or normalization oracle
occurs in these definitions.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Scalar
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {d : ℕ}

/-- The next monomial in long division. -/
def divTerm (r b : K[X]) : K[X] :=
  monomial (r.natDegree - b.natDegree) (r.leadingCoeff / b.leadingCoeff)

private theorem divTerm_step {r b : K[X]} (hr : r ≠ 0) (hb : b ≠ 0)
    (le : b.natDegree ≤ r.natDegree) :
    (b * divTerm r b).natDegree = r.natDegree ∧
    (r - b * divTerm r b).degree < r.degree := by
  have hn := leadingCoeff_ne_zero.mpr hb
  have hc := div_ne_zero (leadingCoeff_ne_zero.mpr hr) hn
  have ht : divTerm r b ≠ 0 := (monomial_eq_zero_iff _ _).not.mpr hc
  have he : (b * divTerm r b).natDegree = r.natDegree := by
    rw [natDegree_mul hb ht, divTerm, natDegree_monomial_eq _ hc, Nat.add_sub_of_le le]
  refine ⟨he,degree_sub_lt ?_ hr ?_⟩
  · rw [degree_eq_natDegree hr,degree_eq_natDegree (mul_ne_zero hb ht),he]
  · rw [leadingCoeff_mul,divTerm,leadingCoeff_monomial,mul_div_cancel₀ _ hn]

def cutTerm (r b : Coeff K d) : Coeff K d := buf d (divTerm (poly r) (poly b))

theorem poly_cutTerm (r b : Coeff K d) :
    poly (cutTerm r b) = divTerm (poly r) (poly b) :=
  poly_buf ((natDegree_monomial_le _).trans ((Nat.sub_le _ _).trans (poly_bound _)))

/-- The state consists of a partial quotient and a remainder. -/
def divStep (b : Coeff K d) (s : Fraction K d) : Fraction K d :=
  if poly b = 0 then s else
  if poly s.2 = 0 then s else
  if (poly s.2).natDegree < (poly b).natDegree then s else
    let t := cutTerm s.2 b
    (s.1 + t, s.2 - product d b t)

def Done (b r : Coeff K d) : Prop :=
  poly r = 0 ∨ (poly r).natDegree < (poly b).natDegree

private theorem divStep_sound {b : Coeff K d} (hb : poly b ≠ 0) (s : Fraction K d) :
    poly b * poly (divStep b s).1 + poly (divStep b s).2 =
      poly b * poly s.1 + poly s.2 ∧
    (Done b (divStep b s).2 ∨
      (¬ Done b s.2 ∧ (poly (divStep b s).2).natDegree < (poly s.2).natDegree)) := by
  by_cases hr : poly s.2 = 0
  · rw [divStep, if_neg hb, if_pos hr]
    exact ⟨rfl,.inl (.inl hr)⟩
  by_cases hl : (poly s.2).natDegree < (poly b).natDegree
  · rw [divStep, if_neg hb, if_neg hr, if_pos hl]
    exact ⟨rfl,.inl (.inr hl)⟩
  obtain ⟨he,lt⟩ := divTerm_step hr hb (Nat.le_of_not_lt hl)
  have hp : poly (product d b (cutTerm s.2 b)) =
      poly b * divTerm (poly s.2) (poly b) := by
    rw [product,poly_cutTerm,poly_buf (he.le.trans (poly_bound _))]
  have hs : poly (divStep b s).2 =
      poly s.2 - poly b * divTerm (poly s.2) (poly b) := by
    rw [divStep, if_neg hb, if_neg hr, if_neg hl]
    exact (poly_sub _ _).trans (by rw [hp])
  constructor
  · rw [hs,divStep, if_neg hb, if_neg hr, if_neg hl]
    simp only [poly_add,poly_cutTerm]
    ring
  · by_cases hz : poly (divStep b s).2 = 0
    · exact .inl (.inl hz)
    exact .inr ⟨not_or.mpr ⟨hr,hl⟩,
      (natDegree_lt_natDegree_iff hz).mpr (by rw [hs]; exact lt)⟩

def divide (a b : Coeff K d) : Fraction K d := ((divStep b)^[d+1]) (0,a)

theorem divide_spec (a b : Coeff K d) (hb : poly b ≠ 0) :
    poly b * poly (divide a b).1 + poly (divide a b).2 = poly a ∧
    Done b (divide a b).2 := by
  let run (k : ℕ) := ((divStep b)^[k]) (0,a)
  have inv (k : ℕ) :
      poly b * poly (run k).1 + poly (run k).2 = poly a ∧
      (¬ Done b (run k).2 → (poly (run k).2).natDegree + k ≤ d) := by
    induction k with
    | zero => exact ⟨by simp [run],fun _ => poly_bound a⟩
    | succ k ih =>
      have e : run (k+1) = divStep b (run k) := Function.iterate_succ_apply' _ _ _
      rw [e]
      obtain ⟨eq,hs⟩ := divStep_sound hb (run k)
      refine ⟨eq.trans ih.1, fun h => ?_⟩
      obtain ⟨hold,hlt⟩ := hs.resolve_left h
      have := ih.2 hold
      omega
  refine ⟨(inv (d+1)).1, by_contradiction fun h => ?_⟩
  have := (inv (d+1)).2 h
  omega

theorem divide_exact (a b : Coeff K d) (hb : poly b ≠ 0) (hd : poly b ∣ poly a) :
    poly b * poly (divide a b).1 = poly a := by
  obtain ⟨eq,done⟩ := divide_spec a b hb
  have hrem : poly b ∣ poly (divide a b).2 := by
    have sub := dvd_sub hd (dvd_mul_right (poly b) (poly (divide a b).1))
    rwa [← eq,add_sub_cancel_left] at sub
  have hr : poly (divide a b).2 = 0 := by
    by_contra hz
    exact (done.resolve_left hz).not_ge (natDegree_le_of_dvd hrem hz)
  simpa only [hr,add_zero] using eq

/-- Euclidean remainder step, padded after completion. -/
def gcdStep (p : Fraction K d) : Fraction K d :=
  if poly p.2 = 0 then p else (p.2,(divide p.1 p.2).2)

def common (p : Fraction K d) : Coeff K d := ((gcdStep^[d+1]) p).1

private def Bezout (a b g : K[X]) : Prop :=
  g ∣ a ∧ g ∣ b ∧ ∃ x y, x*a + y*b = g

private theorem bezout_iter (k : ℕ) (p : Fraction K d)
    (bound : poly p.2 ≠ 0 → (poly p.2).natDegree < k) :
    Bezout (poly p.1) (poly p.2) (poly ((gcdStep^[k]) p).1) := by
  induction k generalizing p with
  | zero =>
    have hz : poly p.2 = 0 := by_contradiction fun h => Nat.not_lt_zero _ (bound h)
    exact ⟨dvd_refl _,by rw [hz]; exact dvd_zero _,1,0,by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hz : poly p.2 = 0
    · rw [gcdStep,if_pos hz]
      exact ih p fun h => (h hz).elim
    rw [gcdStep,if_neg hz]
    obtain ⟨he,done⟩ := divide_spec p.1 p.2 hz
    have next : poly (divide p.1 p.2).2 ≠ 0 →
        (poly (divide p.1 p.2).2).natDegree < k := by
      intro h
      exact (done.resolve_left h).trans_le (Nat.le_of_lt_succ (bound hz))
    obtain ⟨hb,hr,x,y,eq⟩ := ih (p.2,(divide p.1 p.2).2) next
    refine ⟨?_,hb,y,x-y*poly (divide p.1 p.2).1,?_⟩
    · exact he ▸ dvd_add (hb.mul_right _) hr
    · change x * poly p.2 + y * poly (divide p.1 p.2).2 = _ at eq
      calc
        _ = y * (poly p.2 * poly (divide p.1 p.2).1 + poly (divide p.1 p.2).2) +
              (x-y*poly (divide p.1 p.2).1) * poly p.2 := by rw [he]
        _ = _ := by rw [← eq]; ring

/-- The reduced pair is found by two exact divisions by a common gcd. -/
def reduce (p : Fraction K d) : Fraction K d :=
  let g := common p
  ((divide p.1 g).1,(divide p.2 g).1)

theorem reduce_spec (p : Fraction K d) (hb : poly p.2 ≠ 0) :
    poly (common p) ≠ 0 ∧
    poly (common p) * poly (reduce p).1 = poly p.1 ∧
    poly (common p) * poly (reduce p).2 = poly p.2 ∧
    IsCoprime (poly (reduce p).1) (poly (reduce p).2) := by
  have hg : Bezout (poly p.1) (poly p.2) (poly (common p)) :=
    bezout_iter (d+1) p (fun _ => Nat.lt_succ_of_le (poly_bound _))
  obtain ⟨ha,hb',x,y,eq⟩ := hg
  have hn : poly (common p) ≠ 0 := fun hz => hb (zero_dvd_iff.mp (hz ▸ hb'))
  have ea : poly (common p) * poly (reduce p).1 = poly p.1 :=
    divide_exact p.1 (common p) hn ha
  have eb : poly (common p) * poly (reduce p).2 = poly p.2 :=
    divide_exact p.2 (common p) hn hb'
  refine ⟨hn,ea,eb,x,y,mul_left_cancel₀ hn ?_⟩
  rw [mul_add, mul_left_comm (poly (common p)) x, mul_left_comm (poly (common p)) y,
    ea,eb,eq,mul_one]

end BoundedRank.Scalar
