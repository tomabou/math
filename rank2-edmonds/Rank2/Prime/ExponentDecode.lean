import Rank2.Prime.ExponentRank

/-! The second deletion-minimal support determines all multiplicities. A first-mask
label on the second support has multiplicity one, and an omitted one has multiplicity two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}
  {I : Fin r ↪ Fin n} {J : Fin r ↪ Fin p} {y : Primal.Report n p m}

def digit (s t : Support m) (i : Fin m) : ℕ :=
  if s i then (if t i then 1 else 2) else 0

def digits (s t : Support m) : Degree m := Finsupp.equivFunOnFinite.symm (digit s t)

@[simp] theorem digits_at (i : Fin m) : digits s t i = digit s t i := by
  simp [digits]

theorem identify (h : e + d = twice m)
    (hs : ∀ i, i ∈ d.support ↔ s i = true)
    (ht : ∀ i, i ∈ e.support ↔ t i = true) : d = digits s t := by
  ext i
  have hw := DFunLike.congr_fun h i
  have hi := hs i
  have hj := ht i
  rw [Finsupp.add_apply,twice_apply] at hw
  rw [Finsupp.mem_support_iff] at hi hj
  rw [digits_at,digit]
  change (e i : ℕ) + d i = 2 at hw
  change d i ≠ (0:ℕ) ↔ s i = true at hi
  change e i ≠ (0:ℕ) ↔ t i = true at hj
  change (d i : ℕ) = _
  split_ifs with hs ht
  · have h₁ := hi.mpr hs
    have h₂ := hj.mpr ht
    omega
  · have h₁ := mt hj.mp ht
    omega
  · exact not_not.mp (mt hi.mp hs)

theorem second_nonzero (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (hn : minor a y.2.1 I J ≠ 0) (ht : Optimal (input a y) t) :
    (border a y.2.1 t I J).det ≠ 0 := by
  have hf := (full hI hJ a (Support.all m)).mpr ((reciprocal ..).ne hn)
  exact (full hI hJ a t).mp (ht.1.trans hf)

theorem second_exact (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (ht : Optimal (input a y) t)
    (he : (border a y.2.1 t I J).det.coeff e ≠ 0) :
    (border a y.2.1 (Support.all m) I J).det.coeff e =
      (border a y.2.1 t I J).det.coeff e ∧ ∀ i, i ∈ e.support ↔ t i = true := by
  let G := (border a y.2.1 (Support.all m) I J).det
  have hu : (eraseVars t G).coeff e ≠ 0 := by rwa [show G = _ from rfl,shrink hI hJ]
  have ha : Allowed t e := by
    by_contra h
    exact hu ((coeff_erase t e G).2 h)
  have hc := (coeff_erase t e G).1 ha
  rw [show G = _ from rfl,shrink hI hJ] at hc
  refine ⟨hc.symm,fun i => ⟨ha i,fun hi => ?_⟩⟩
  by_contra hm
  have hd : Allowed (Support.drop t i) e := by
    intro j hj
    have hji : j ≠ i := fun eq => hm (eq ▸ hj)
    simpa [Support.drop,hji] using ha j hj
  have hq := (coeff_erase (Support.drop t i) e G).1 hd
  have hc' : G.coeff e ≠ 0 := hc ▸ he
  have hr : (eraseVars (Support.drop t i) G).coeff e ≠ 0 := hq ▸ hc'
  change (eraseVars _ (border _ _ _ _ _).det).coeff e ≠ 0 at hr
  rw [shrink hI hJ] at hr
  have hx := (full hI hJ a _).mpr (ne_of_coeff hr)
  have hy := (full hI hJ a _).mpr (ne_of_coeff he)
  exact (ht.2 i hi).ne (hx.trans (hy.symm.trans ht.1))

theorem first_exact (hs : Optimal a s) (hr : r = Pencil.rank a (Support.all m))
    (hd : (minor a s I J).coeff d ≠ 0) :
    (minor a (Support.all m) I J).coeff d ≠ 0 ∧
    ∀ i, i ∈ d.support ↔ s i = true := by
  rw [← hs.1] at hr
  subst r
  exact hs.exact hd

end Rank2.Exponent

