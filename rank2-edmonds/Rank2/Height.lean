import Rank2.Arch.Rational

/-! Height with a common (nonzero) scale. On the rationals the scale
can be an ordinary denominator. In the term model it is an expression
in the input parameters. A witness is never inspected by the solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
variable {K : Type} [Field K]

def Fits (g : Gauge K) (d : K) (b : ℕ) (x : K) : Prop :=
  d ≠ 0 ∧ ValidScale g b d ∧ ValidScale g b (x*d)

namespace Fits
variable {g : Gauge K} {d e x y : K} {b c : ℕ}

theorem height_le (hx : Fits g d b x) : height g x ≤ b+2 := by
  cases g with
  | none => exact Nat.zero_le _
  | some r => exact r.price hx.1 (hx.2.1 r rfl) (hx.2.2 r rfl)

theorem mono (hx : Fits g d b x) (h : b ≤ c) : Fits g d c x :=
  ⟨hx.1,hx.2.1.mono h,hx.2.2.mono h⟩

theorem zero (g : Gauge K) (hd : d ≠ 0) (hb : ValidScale g b d) : Fits g d b 0 :=
  ⟨hd,hb,by rw [zero_mul]; exact ValidScale.zero g⟩

theorem zero' (hx : Fits g d b x) : Fits g d b 0 :=
  zero g hx.1 hx.2.1

theorem one (g : Gauge K) (hd : d ≠ 0) (hb : ValidScale g b d) : Fits g d b 1 :=
  ⟨hd,hb,by rwa [one_mul]⟩

theorem neg (hx : Fits g d b x) : Fits g d b (-x) :=
  ⟨hx.1,hx.2.1,by rw [neg_mul]; exact hx.2.2.neg⟩

theorem add (hx : Fits g d b x) (hy : Fits g d b y) : Fits g d (b+1) (x+y) :=
  ⟨hx.1,hx.2.1.mono (Nat.le_succ _),by rw [add_mul]; exact hx.2.2.add hy.2.2⟩

theorem sub (hx : Fits g d b x) (hy : Fits g d b y) : Fits g d (b+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Fits g d b x) (hy : Fits g e c y) : Fits g (d*e) (b+c) (x*y) :=
  ⟨mul_ne_zero hx.1 hy.1,hx.2.1.mul hy.2.1,
    by rw [mul_mul_mul_comm]; exact hx.2.2.mul hy.2.2⟩

theorem scale (hx : Fits g d b x) (he : e ≠ 0) (hc : ValidScale g c e) :
    Fits g (d*e) (b+c) x := by
  simpa only [mul_one] using hx.mul (one g he hc)

theorem inv (hx : Fits g d b x) : ∃ e, Fits g e b x⁻¹ := by
  by_cases h : x = 0
  · rw [h,inv_zero]
    exact ⟨d,hx.zero'⟩
  exact ⟨x*d,mul_ne_zero h hx.1,hx.2.2,by rw [inv_mul_cancel_left₀ h]; exact hx.2.1⟩

theorem div (hx : Fits g d b x) (hy : Fits g e c y) : ∃ a, Fits g a (b+c) (x/y) := by
  obtain ⟨a,ha⟩ := hy.inv
  rw [div_eq_mul_inv]
  exact ⟨_,hx.mul ha⟩

theorem of_height (hx : height g x ≤ b) : ∃ d, Fits g d b x := by
  cases g with
  | none => exact ⟨1,one_ne_zero,ValidScale.one _,fun f h => nomatch h⟩
  | some f =>
    obtain ⟨d,hd,hb,hx'⟩ := f.repr x
    refine ⟨d,hd,?_,?_⟩
    · rintro u he
      cases he
      exact f.mono hb hx
    · rintro u he
      cases he
      exact f.mono hx' hx

variable {ι : Type}

theorem sum {s : Finset ι} {u : ι → K} (hd : d ≠ 0) (hb : ValidScale g b d)
    (hu : ∀ i, Fits g d b (u i)) (hc : s.card ≤ 2^c) :
    Fits g d (b+c) (∑ i ∈ s, u i) := by
  refine ⟨hd,hb.mono (Nat.le_add_right ..),?_⟩
  rw [Finset.sum_mul]
  exact ValidScale.sum (fun i => (hu i).2.2) hc

theorem prod {u : ι → K} (s : Finset ι) (hu : ∀ i, Fits g d b (u i)) :
    Fits g (d^s.card) (b*s.card) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (one g (b := 0) (d := 1) one_ne_zero (ValidScale.one g))
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, pow_succ', Nat.mul_succ,
      Nat.add_comm]
    exact (hu i).mul ih

theorem common [Fintype ι] {u : ι → K} (hu : ∀ i, height g (u i) ≤ b) :
    ∃ d, d ≠ 0 ∧ ValidScale g (b*Fintype.card ι) d ∧ ∀ i, Fits g d (b*Fintype.card ι) (u i) := by
  classical
  choose e he using fun i => of_height (hu i)
  have hl (s : Finset ι) : (∏ i ∈ s, e i) ≠ 0 ∧ ValidScale g (b*s.card) (∏ i ∈ s, e i) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (he i).1,ValidScale.prod s fun i => (he i).2.1⟩
  refine ⟨∏ i, e i, (hl Finset.univ).1, (hl Finset.univ).2, fun i => ?_⟩
  have h := hl (Finset.univ.erase i)
  have hm := (he i).scale h.1 h.2
  have heq : b*Fintype.card ι = b + b*(Finset.univ.erase i).card := by
    rw [← Finset.card_univ, ← Finset.card_erase_add_one (Finset.mem_univ i), Nat.mul_succ,
      Nat.add_comm]
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← heq] at hm
  exact hm

end Fits
end Rank2
